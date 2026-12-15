# Extending the matching witnesses by one level

The [probe diagram](prime-class.md#probe-diagram) supplies ordinary
supports $`S`$ through $`2p`$ vertices and
[localized witnesses](prime-class.md#pinned-tables-over-the-integers-localized-at-p)
through $`p-1`$, with point masses on all visible subsets of any given
pin of size at most $`p`$. We use them to prove integer cohomological
consistency through **$`p`$ original variables**. We impose no extra
saturated arrow laws at this last level.

The proof works for both the [binary group instance](prime-class.md#the-binary-group-instance)
and the [smaller Mal'tsev templates](small-templates.md). In either
case each new variable reads one old vertex, the resulting images of
$`S`$ satisfy all visible constraints, and the new domains have Mal'tsev
operations preserving the constraints. We use one additional property.
In any product of the assigned sorts, after the unary memberships,
each nonempty closed subset has size a power of $`p`$, with every
projection having equal-sized nonempty fibers.
For the group instance this follows from subgroup cosets. The smaller
examples verify the property directly.

## Completing facets in a Mal'tsev relation

Let $`U`$ be a finite set with at least two members. Let $`T`$ be a
nonempty relation on $`U`$ closed under coordinatewise Mal'tsev operations
$`m(x,y,y)=m(y,y,x)=x`$. Write $`T_i`$ for its projection omitting $`i`$.
Suppose a table is given on each $`T_i`$,
with coefficients in a commutative ring. For $`i\ne j`$ form a bipartite
graph on $`T_i,T_j`$ by joining the two projections of each element of $`T`$.
There exists a table on $`T`$ with all prescribed facet tables if and only
if, for every pair, the two tables have the same sum on each connected
component of this graph.

Necessity is immediate by summing a table on $`T`$. For sufficiency,
partition $`T`$ into components under changes in one coordinate at a time.
Each component is a Cartesian product. Indeed the set of allowed
replacements at $`i`$ is unchanged by a step from $`t`$ to $`t'`$ at
$`j\ne i`$. If $`b`$ is allowed at $`i`$ in $`t`$, apply
$`m(t[i\leftarrow b],t,t')`$ to obtain $`t'[i\leftarrow b]`$. Reverse the
step to get equality. A step at $`i`$ preserves the same set trivially.
Thus arbitrary combinations of these replacements occur in a component.

Different components have disjoint projections on every facet. Within
one product component the connected components of the two-facet graph
are exactly the choices on $`U\setminus\{i,j\}`$. The assumed agreements
therefore give consistent tables $`\lambda_F`$ on all proper subsets
$`F\subsetneq U`$ inside this product, by projecting from any containing
facet. Fix a point $`b`$ of the product. An extension there is

```math
\sum_{F\subsetneq U}(-1)^{|U|-|F|+1}
       \lambda_F\otimes \delta_{b|_{U\setminus F}}.
```

After deleting one coordinate, terms paired by toggling it cancel,
leaving the designated facet. Combine the extensions over the product
components. No division is involved.

## Two old vertices over a fixed stem

We prove the needed agreements in the old diagram, for the localized
tables of any one pin. Fix outcomes $`s`$ of a stem of at most $`p-2`$ old
vertices in $`S`$, and take two other distinct vertices $`v,w`$. Join a $`v`$-outcome
to a $`w`$-outcome if they are jointly allowed in $`S`$ with $`s`$. Keep
only outcomes allowed with the stem, each of which has a neighbor by
ordinary extension. We claim
that the localized tables on the stem with $`v`$ and on the stem with $`w`$,
both at the specified stem values, have equal sums on each component.

For each vertex, record the following **observed bits**.

* Its probe tests, including any accompanying probe, together with the
  endpoint test for a real row or column.
* At a row or column, all its incident edge bits. At an edge query,
  its one edge bit. At other vertices there are no edge bits.

An outcome is exactly a specification of these bits of the indicated
kind. A selected edge also requires its real endpoint test if any,
whether or not explicitly observed. This implication adds no observed
bit. No vertex observes two tests from the same replica, and all tests
observed at one vertex are mutually exclusive.
So are all edge bits observed at one vertex.

**Components.** The components are the common specifications of the
bits observed at both $`v`$ and $`w`$. Clearly the common bits are constant
on each component. For the converse fix a specification that occurs
on some edge. Let $`L`$ consist of the stem requirements and these common
bits, including the endpoint tests required by every positive edge.

A fallback at one of the two vertices uses just the tests required
by $`L`$, answering every other observed test negatively. At an edge
query it answers one only if required by $`L`$. At a row or column
it keeps an edge required by $`L`$ there. If there is none it leaves
an unforced real position inactive. For a dummy or forced active
position without an edge, it takes a fresh permitted edge to a dummy
on the other side, respecting $`L`$. This last edge is the only choice
in a fallback. It implies no additional positive test beyond $`L`$.

Here and below, a fresh dummy is available with room to spare.
An old stem outcome excludes at most one such choice. A previously
selected edge excludes its used dummy, and a forbidden edge query
excludes at most one edge. Negative bits of other incident edges
of an already assigned row or column add no obstruction, since either
its own edge is already prescribed, or the used endpoint is already
counted. An inactive real position cannot be the opposite dummy.
The two edge-observation sets intersect in at most one edge, unless
both vertices refer to the same row or column of a matching. In that
case all its edge bits are common, so the position is already determined
and no fresh choice is needed. Otherwise the common bits exclude at
most one more choice, and one fixed partner outcome excludes at most
one more. There are at least $`d-1`$ dummies on the opposite side,
leaving at least three available choices even after these exclusions.

From a given edge of the graph, keep the $`v`$-outcome and replace the
$`w`$-outcome by the extension rule using $`L`$ and this fixed outcome
at $`v`$. In particular use only required tests and, if a fresh edge
is needed, choose one to a dummy. This is possible by the preceding
counts and the existing joint completion. The new $`w`$-outcome forces
no positive edge observed at $`v`$ beyond $`L`$, since such an edge
would be common. It forces no positive test observed at $`v`$ beyond
$`L`$ either. Indeed every positive test forced at $`w`$ is explicitly
observed there, except possibly a test forced by a previously required
edge. Any such prior edge is either in $`L`$ or was observed at $`v`$
as well, and hence is common. A fresh edge goes to a dummy, so any
real endpoint of it is the tested position itself.

Consequently one can now switch to a fallback at $`v`$ compatible with
this partner, since all negative answers on unforced bits are possible,
and its possible new edge can avoid the partner. Then switch to a
fallback at $`w`$ in the same way. The fallback pairs form a connected
graph. If no fresh edge is needed on one side, its fixed outcome is
compatible with every fallback on the other side. If both sides
need fresh edges, the only possible interference is a collision at
a dummy. A fresh edge at one vertex cannot use the queried endpoint
of the other vertex, since then the edge would be common. Thus each
choice excludes at most one choice on the other side. With at least
three choices per side any two vertices on one side have a common
neighbor. This proves the component description.

**Component sums.** For a specification on the common tests write
$`D_0`$ for its indicator, using the required test if there is one,
and one minus the sum of the listed tests if all are negative.
Use the same rule $`Z_0`$ for the common edges. Empty sets give one.
Let $`P_s`$ be the product of the stem outcome indicators.
On either side the sum of the entries with these common bits
equals the evaluation of

```math
P_s D_0 Z_0.
```

For probe and edge vertices this follows by summing the indicators
literally. At a row or column a required common edge fixes the
choice and implies the active endpoint. If all common edges are
forbidden, sum over the other edges using (3) in the
[localized construction](prime-class.md#pinned-tables-over-the-integers-localized-at-p),
subtracting the forbidden edges from the active indicator.
Add the inactive term if allowed. If the endpoint test itself
is common, retain only its required activity status. These formulas
give $`D_0 Z_0`$ since a selected edge implies its endpoint test
and distinct observed tests are mutually exclusive. Equation (3)
is applicable with the at most $`p-2`$ stem testers, since any condition
on a subset of the accompanying probe is a sum of its outcome
indicators. Outcomes not compatible with the stem have zero
contribution by support. This proves the claimed equalities on
components, including when a fixed pin has caused additional zeros.

## Extending the localized tables on actual variables

Let $`S'`$ be the image of the old supports on the new variables by
their one-vertex readings. Write $`T(U)`$ for the closure of $`S'(U)`$
under the given Mal'tsev operations, through size $`2p`$. These sets
are nonempty, restriction is onto by lifting every input of a term,
and all visible constraints hold.

First take a pin in $`S'(P)`$, $`|P|\le p`$. Lift the pin and push the
corresponding localized tables forward through width $`p-1`$.
For each $`U`$ of size $`p`$ we extend its facet tables to a table on
$`T(U)`$ independently. If $`U=P`$, take the prescribed point mass, since
all its proper subsets have the required tables. If its readings use
fewer than $`p`$ old vertices, simply push their joint table forward.

Otherwise all readings are distinct old vertices. For two facets of
$`U`$ fix the old outcomes on the $`p-2`$ common vertices. The graph
from the preceding section maps by the readings into the two-facet
graph of $`T(U)`$, since an allowed joint old assignment gives an element of
$`S'(U)\subseteq T(U)`$. Thus every old component maps into one new
component. The two facet tables have equal sums on each new component
by summing the old component equalities over all old stems and
components. This uses no injectivity of the readings. The Mal'tsev
completion criterion now gives the required extension over
$`\mathbb Z_{(p)}`$. The resulting tables are compatible since the
new contexts are all maximal and have their prescribed facets.

For any pin $`t\in T(P)`$, $`|P|\le p`$, express it using a Mal'tsev term
on image pins. Apply that term to the product of the corresponding
localized witnesses, yielding compatible tables through width $`p`$
pinned to $`t`$. Clearing denominators gives integer tables of mass $`N`$
prime to $`p`$, with pinned marginal $`N\delta_t`$.

As a second system, for each $`|U|\le p`$ take the uniform distribution
on $`T(P\cup U)`$ conditioned on $`t`$, and project to $`U`$. Only $`2p`$
vertices are needed. The pin fibers are closed and nonempty, and
restriction between them is onto. These distributions are therefore
compatible with denominators powers of $`p`$ by the additional property
above. Clear denominators to obtain integer tables of mass $`p^a`$
pinned to $`p^a\delta_t`$. A Bézout combination gives a mass-one
integer witness for $`t`$. Thus the family $`T`$ truncated to width $`p`$
satisfies all [fixed-point requirements](fixed-point.md#stable-families).

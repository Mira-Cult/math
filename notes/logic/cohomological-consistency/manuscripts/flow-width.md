# Sharp dependence on arity in the integer lower bounds

**Theorem.** Let $`p`$ be a prime and $`r\ge3`$. The following templates
have integer cohomological width exactly $`r+p-1`$.

* All cosets on $`W^s`$ through arity $`r`$, where $`W=C_p\wr C_p`$,
  $`s\ge1`$ and $`sr\ge p`$.
* For odd $`p`$, a template on the $`5p^3`$ elements of the
  [five sorts](small-templates.md#the-basic-operation) with the same
  Mal'tsev operation, all singletons and maximum arity $`r`$.

The [group upper bound](wreath.md#reduction-of-the-proof) applies
to the first case. For the second, the
[vector-space upper bound](vector-growth.md#an-elementary-field-upper-bound)
applies with $`D=p`$. Indeed each correction polynomial in the five
operations is homogeneous of degree $`p`$ and vanishes identically when
the first two inputs are zero. Its degree in the third input is
therefore at most $`p-1`$, the only bound needed on the right side
of the difference equation for $`g`$ there. Both upper bounds use
only mass-one tables over $`\mathbb F_p`$.

We construct inconsistent instances admitting a common stable family
with separate integer witnesses for **every** pin through width

```math
K=r+p-2,\qquad k=p-1,\qquad q=r-2.
```

The $`k`$-vertex matching tables of the
[prime-class example](prime-class.md) will supply some of the needed
data. We split the matching equations into rows of arity $`r`$ and
prove that all remaining entries can be chosen by working with
individual Boolean events.

## Probes and comparisons

Use the [probe vertices and their forgetting arrows](prime-class.md#probe-diagram)
with $`2p-1`$ replicas per color. The number $`c`$ of colors and number
$`m`$ of settings per replica will both be sufficiently large compared
with $`K`$, with $`cm\equiv2\bmod q`$. Write $`e_{ijb}`$ for the setting
test at color $`i`$, replica $`j`$, setting $`b`$. A probe at one color
observes at most one test per replica and has mutually exclusive
positive outcomes. Keep the probe part alone of either construction
below, with all internal constraints and all forgetting equalities.

* Use the [wreath product variables](wreath-obstruction.md#group-constraints)
  on each probe, [blocking](wreath.md#blocking) internal rows as
  necessary. Keep single $`W`$ variables in one factor. Also impose that
  the constant coefficient of the module of $`g(a,b)`$ equals the
  slope of $`h(\langle b\rangle)`$. Both readings are homomorphisms
  to $`\mathbb F_p`$, and the canonical labels satisfy the equality.
* Or use the [five-sort constraints](small-templates.md#constraints)
  with their projective line of tests.

In either construction we have a normalized linear form $`\mu`$
on each probe, called $`t`$ in the five-sort argument. The variable
$`g(a,b)`$ has a slope $`\mu(a)`$ and a vector $`V(a,b)`$ with a scalar
projection $`\mu(b)`$. These are the module in the group construction,
and the last two entries in the five-sort case. A coordinate
$`L_b(a)`$ of $`V(a,b)`$ gives a tensor $`F`$ by extracting the
coefficient of $`\lambda_1\cdots\lambda_{p-1}`$ at
$`a=\sum_{l=1}^{p-1}\lambda_l e_l`$, with a fixed nonzero scaling in
the five-sort case. For pairwise disjoint test indicators on a probe,
both [group](wreath-obstruction.md#extracting-the-obstruction) and
[five-sort](small-templates.md#retrieving-the-distinguished-argument)
constructions give

```math
\sum_j F(e_1,\ldots,\widehat e_j,\ldots,e_p,e_j)
     =\prod_i\mu(e_i).                                          \tag{1}
```


For each color $`i`$, two distinct replicas $`j,j'`$, and accompanying
probe $`J`$ omitting these replicas, take every
$`a=\sum_{t\in J}\lambda_t e_t`$. Include $`J=\varnothing`$.
Compare the sums

```math
\sum_b V(a,e_{ijb})=\sum_b V(a,e_{ij'b}) .                      \tag{2}
```

Each variable here belongs to the probe $`J`$ enlarged by its one
endpoint test. At a canonical label each vector is just its endpoint
bit times a fixed coordinate vector, denoted by $`1`$. In the group
case $`K(aT)=1`$ whenever the endpoint bit is one, since $`a=0`$ then.
Here $`K(X)`$ is the polynomial of the [wreath product](wreath.md#reduction-of-the-proof).

All partial sums in a comparison use the same slope $`\mu(a)`$,
with auxiliary variables of the same type as $`g`$. An equation on
a signed sum of their vectors, requiring common slope and zero sum,
is a subgroup condition for the group, since the actions on all
summands agree. In the five-sort case it is preserved because the
bottom correction is linear in the second entries at common first
coordinates. We will also use the scalar normalization

```math
\sum_{i,b}\mu(e_{i1b})=1 .                   \tag{3}
```

Use $`\mathbb F_p`$ variables tied by binary projections to these
scalars. They use a subgroup of order $`p`$ in the group case, or the
second axis of the first sort in the five-sort case. Both carry
ordinary signed sums, and all scalar affine equations are allowed.

These requirements are inconsistent. For each color, (2) at
$`J=\varnothing`$ makes $`x_i=\sum_b\mu(e_{ijb})`$ independent of $`j`$.
Taking coefficients in (2) for $`|J|=p-1`$ makes the corresponding
sum of $`F((e_t)_{t\in J},e_{ijb})`$ independent of the replica outside
$`J`$. Summing (1) over all $`p`$-sets of replicas and their settings,
each list of $`p-1`$ remaining tests has $`p`$ equal contributions,
so $`\binom{2p-1}{p}x_i^p=0`$. The binomial coefficient is one mod $`p`$.
This contradicts (3).

## Implementing the sums

Give each comparison in (2) its own bipartite graph. The real rows
and columns are its two lists of settings. Add $`d`$ dummy positions
on each side. The normalization graph has the $`cm`$ real rows of
(3), no real columns, $`d-1`$ dummy rows and $`d`$ dummy columns.
Choose $`d`$ sufficiently large after all other parameters. Include
all edges except real-to-real ones. Some edges will have parallel
copies.

Use one flow variable at each edge. Impose at each vertex a sum of
incident flows equal to the following charge.

* In (2) the charge is the corresponding vector at a real position
  and zero at a dummy. All variables in the comparison have common
  slope. This is imposed in the sum rows, with binary projection
  equalities to the common slope if needed.
* In (3) the charge is the corresponding scalar at a real row and
  one at any dummy.

Summing the rows and columns proves the required identities.

Order each star of incident edges and impose its equation by a path
of rows. A variable on each internal boundary keeps the running
sum. The first and last chunks have $`q+1`$ edges each and all
interior chunks have $`q`$ edges, with this exception. At each real
position one designated interior chunk has $`q-1`$ edges. Subtract
the external charge in that step. Thus every row has arity $`q+2=r`$.
The terminal target for a real position is zero. A boundary
variable at a real position before the designated chunk reads a
prefix sum, and after it reads the negative of a suffix sum. We
call all boundary variables prefixes. This convention includes
$`q=1`$, when the charge step has no graph edge.

### Choice of orders

We require degree $`2\bmod q`$ at dummies and $`1\bmod q`$ at real
positions. The required degree totals agree modulo $`q`$ by symmetry
or $`cm\equiv2\bmod q`$. Pick a dummy hub on each side. Add fewer
than $`q`$ parallel copies from each left vertex to the right hub
to adjust its degree. Then adjust each right vertex via the left
hub. The left hub stays correct by the congruence of totals. Every
multiplicity is at most $`2q-1`$.

Put $`B=2K`$. Require that no edge is among the first or last $`B`$
positions at both ends, and that any consecutive $`B+1`$ edges at
one vertex have distinct neighbors. To see feasibility, first
select $`2B`$ distinct outgoing edges at each vertex to occupy its
ends, using only original edges with dummy neighbors. Between dummies orient the original edges cyclically by
the difference of their indices modulo $`d`$, splitting differences
into two nearly equal parts for the two directions. If needed omit
one dummy row. Edges at real positions can point toward dummies.
All vertices thus have enough choices even at the hubs. First lay
out the ends and the remaining original edges, then insert the extra
copies one by one. Choose a middle gap farther than
$`B`$ entries from all previous occurrences of that neighbor.
This is possible since there are at most $`2q-1`$ occurrences
and $`d`$ is arbitrarily large. Insertion only increases previous
distances. Choose the designated interior chunk after ordering.

## The support family

Use the [ordinary matching supports](prime-class.md#ordinary-supports)
on probes and stars with the following conventions. Each graph uses
its own matching bits. A real position is active according to its
test, a dummy always. A star observes the accompanying probe $`J`$
(empty in (3)), the activity of its own position and one chosen edge
if active. It permits inactivity only at a real position. Selected
edges cannot conflict and require both endpoints active. Test bits
of different replicas of one color cannot be positive together.
A nonzero outcome of $`J`$ thus forbids every edge with a real endpoint
in that comparison. The chosen copy of a parallel edge is part of
the label.

On any at most $`4K`$ probes and stars take exactly the simultaneous
outcomes obeying these conditions, including consistency of all
bits read more than once. A star reads all its incident edge bits.
Restriction is onto by the [same extension rule](prime-class.md#ordinary-supports).
Use only the required positive tests, retain prescribed edges,
leave unforced real positions inactive and use a fresh dummy
neighbor for any other required match. There are arbitrarily many
dummy neighbors. An already read star excludes at most one such
neighbor, unless it has already determined the new choice. There
are no stand-alone edge queries.

Fix in each graph for (2) a reference perfect matching $`\pi`$ of its
dummy positions, with one specified copy per chosen pair. Write
$`z_e`$ for the actual chosen-edge bit. The observation at a comparison
edge is the scalar

```math
y_e=\left(1-\sum_{t\in J}e_t\right)(z_e-\pi_e)
```

times the vector $`1`$, with slope given by $`a`$ on $`J`$. This has
zero dummy charges and the correct real charges, since at a
nonzero outcome of $`J`$ every real position is inactive. In (3) use
$`y_e=z_e`$ directly. Read each prefix by the indicated sum, or by
the negative suffix after a real charge. Each such scalar reading
has the form $`\sigma_f\zeta_f`$, where $`\sigma_f\in\{1,-1\}`$ is
fixed and $`\zeta_f`$ is Boolean. Indeed the relevant set of edges
is incident to one vertex, so its sum of $`z_e`$ is a bit, and its
sum of $`\pi_e`$ is zero or one. The same holds for a single edge.
A positive $`\zeta_f`$ requires zero outcome of its accompanying
probe. At a real star it also requires the endpoint test, for
any of its prefixes or incident edges.

Every actual variable now has a single-vertex reading. Internal
probe variables, including any blocks, use their probe. A prefix
uses its star and an edge can use either endpoint. Call the image
on a context $`U`$ of at most $`2K`$ actual variables $`S'(U)`$. One may
use all the relevant probes and both endpoints of every observed
edge, or any cover by such readings. These images agree by
extension. They restrict onto one another and all visible constraints
hold. In particular an entire sum row can be read at its star, with
its real charge read from the endpoint test together with $`J`$.

Let $`T(U)`$ be the closure of $`S'(U)`$ under the indicated Mal'tsev
operation. All constraints are preserved and restriction remains
onto by extending the inputs of each term separately. We will use
$`T`$ at width $`K`$ and its larger sets for conditional uniform
tables.

## Localized weights on individual observations

Fix an image pin in $`S'(P)`$, $`|P|\le K`$, lifting to at most $`2K`$
probes and stars. Use the
[localized construction](prime-class.md#pinned-tables-over-the-integers-localized-at-p)
over $`\mathbb Z_{(p)}`$ through $`k`$ old vertices. We spell out the
changes in parameters and observations.

Fix the probe and activity literals and all star choices of the
lift, including any implied positive test at an opposite endpoint.
Take $`c,m>4K+k`$. In each graph preselect the required edges,
padding by dummy pairs to $`b_0`$ edges where
$`2K\le b_0<2K+p`$ and $`d-b_0\equiv-1\bmod p`$. An inactive star
requires no preselection since its test is zero. For each underlying
pair use just its preselected copy or, otherwise, one chosen
representative copy in the weights. The other copies have zero
chosen-edge bit. These choices preserve the lift. They place no
restriction on which copies occur in the ordinary supports.

As in the localized construction use $`k`$ square-zero indeterminates
$`X_i`$ on colors without required tests, and zero on all other colors.
On every replica not set entirely to zero retain $`k`$ free settings.
These choices are possible since each vertex of the lift fixes at
most one test per replica and touches at most one color. For $`h`$
distinct free settings in a replica with $`u`$ prescribed ones use
$`(X_i-u)_h/(k)_h`$, with falling factorials. In a comparison graph
divide by $`(d-b_0+X_i)_l`$ for $`l`$ distinct free matching edges,
after including their endpoint tests. In the normalization graph
divide by $`(d-b_0)_l`$. Multiply over graphs and apply the functional
$`\ell(\prod_{i\in I}X_i)=1/(k)_{|I|}`$.

All row and column sum identities in that construction apply with
these substitutions. Indeed every tester vertex contributes at
most one setting in each replica, including real endpoints and the
accompanying probe, and involves at most one color. The $`k-1`$
other testers thus allow the sum over a new opposite endpoint
to replace its setting sum by $`X_i`$. At a normalization column
they allow $`\sum_i X_i`$ to be replaced by one under $`\ell`$.
These cancel the next falling-factorial divisors as in equation
(3) of that proof. A graph with parallel edges uses only one
representative per pair, and the graphs for different comparisons
are separate factors. We therefore have mass-one compatible tables
on the old supports, pinned to the prescribed labels on every
visible subset of the lift.

Use their integrals to assign a weight to a product of distinct
positive bits $`e_t,\zeta_f`$ whenever the bits can all be read at
at most $`k`$ probes and stars. A star can read all its incident
edges, its own prefixes, its accompanying probe and its own
endpoint test. This integral is independent of the cover. Indeed
expand each $`\zeta_f`$ in edge bits and accompanying probe bits
by the preceding formulas. Within any one star repeated edge
indicators reduce by idempotence and distinct selected edges
conflict. Thus every consistent monomial uses at most $`k`$ matching
edges in total, with the same weight for any choice of reading
endpoints. Test bits of an observed real position use its active
indicator, equal to the sum of the incident indicators under the
localized evaluation. If another edge at that position is required,
the equality holds already by the monomial relations. Otherwise
one can sum at the position with the at most $`k-1`$ other testers,
including the accompanying probe as in the cited calculation.
This proves cover independence also for tests read at stars.

For all products with no such cover, set the weight equal to one
if all the bits occur positively among the readings of the lifted
pin, and zero otherwise. Here include all observed probe bits,
including accompanying ones, and the $`\zeta_f`$ of pinned flow
readings. Use the value one on the empty product. All values on
products of pin readings are now the prescribed point values.
For a product covered elsewhere by at most $`k`$ vertices, this
also follows directly from the substitutions. Pinned stars have
a preselected incident edge or their real test fixed to zero,
and all pinned probe bits are fixed.

Take marginals on these bits by expanding negative literals as
one minus the bit and reducing repetitions. This gives compatible
signed tables of mass one by construction. For each actual
variable observe its whole probe, or its flow bit and whole
accompanying probe. Push the tables to actual labels. The probe
outcomes are well defined on the support, since every positive
monomial containing incompatible tests has zero weight. The
same is true for a positive flow bit with a positive accompanying
test. Such statements hold for the extra assigned products as
well, since the pin comes from the ordinary supports.

If all these observations use at most $`k`$ old vertices the result is
the old pushforward, supported on $`S'(U)`$. We must still prove
support on $`T(U)`$ for the other contexts, even though the extra
products were assigned without using joint matching tables.

## Scalar changes in the closed support

Fix a context $`U`$, $`|U|\le K`$. In a graph let $`B_0`$ consist of
the stars having observed prefixes and both endpoints of every
observed edge. Use all edges incident to $`B_0`$ as formal scalar
variables, including those to outside neighbors. We claim that
$`T(U)`$ permits the following translations, without changing any
probe readings or any slopes. Take arbitrary scalar increments on
these edges in $`\mathbb F_p`$ with sum zero at every vertex of
$`B_0`$. Translate all observed edge and prefix values by the
corresponding linear increments times $`1`$. At a prefix use the
prefix sum, equivalently the negative suffix sum for increments.

In fact, differences between two ordinary matching configurations
with identical tests give translations. For the group take
$`xy^{-1}z`$, with the first two arguments the two configurations
and the third an arbitrary member of $`T(U)`$. At equal slopes in
the first two arguments this adds precisely their module difference.
For the five sorts use $`M(z,y,x)`$ with these same data, where $`M`$ is
the Mal'tsev operation. The correction on a flow variable vanishes
since the last two slopes agree. All unchanged coordinates use a
Mal'tsev identity. Such translations can be added and repeated,
so we get their entire scalar span.

For each vertex of $`B_0`$ reserve a private edge to a distinct
outside dummy. For every other edge take the increment one there,
compensated by minus one on the private edge of each endpoint in
$`B_0`$. These increments span all the claimed ones. To realize a
generator, set all tests to zero except that a real endpoint, if
any, has its test set to one. In particular the accompanying probe
is zero. In the first configuration select this edge, and in the
second use the private edges of its endpoints in $`B_0`$ instead.
Use private edges for every other active vertex of $`B_0`$ in both
configurations. If the chosen edge reaches an outside dummy, allow
that dummy to be avoided by all the private choices. For a fixed
choice of private edges one can ensure this even if the edge
reaches another vertex's private dummy. In that case, for this
comparison only, use a fresh outside dummy at that other vertex
in both configurations. All other graphs and probes can be kept
identical in the two configurations, since the tests agree. This
proves the claim.

## Sparse configurations of prefixes

Consider a context whose observations cannot all be read on $`k`$
old vertices. Count an actual probe variable as one vertex, and
in each graph use the stars having observed prefixes and one
endpoint of each remaining observed edge. This reads every
accompanying probe as well. Let $`h_v`$ be the number of observed
prefixes at a star and $`e`$ the number of observed edges incident
to stars with $`h_v>0`$, counting each edge once. This cover saves
$`e+\sum_{h_v>0}(h_v-1)`$ vertices. Therefore

```math
e+\sum_{h_v>0}(h_v-1)\le K-k-1=q.
```

Call a star heavy when $`h_v\ge2`$, and let $`H`$ be the total number
of heavy stars. In particular $`e+H\le q`$.

To prescribe arbitrary translations on the observed flows, at each
vertex of $`B_0`$ the prefixes cut the ordered edges into intervals.
The required translations prescribe the interval sums, with total
zero, as well as the individually observed increments. Initialize
all unobserved increments at zero. We show how to correct interval
sums. Call an interval short if it has at most $`B=2K`$ edges.
Each longer interval has an edge to a neighbor outside $`B_0`$,
since $`|B_0|\le B`$ and $`B+1`$ consecutive neighbors are distinct.
Thus the long intervals can be corrected independently at the end.

At heavy stars each short interval of length at least $`q`$ has
an unobserved edge avoiding all other heavy stars, since at most
$`e+H-1\le q-1`$ edges are excluded. The only shorter possibility is
exactly the charge chunk of length $`q-1`$ at a real position. If
such a chunk has no edge available by this rule, then $`e+H=q`$,
all $`e`$ counted edges lie in that chunk and all other heavy stars
are among its opposite dummy neighbors via unobserved edges.
In particular there is only one such blocked charge chunk.
If $`H>1`$, first correct it using one of those unobserved edges
to a heavy dummy. The other heavy intervals can then all use
their edges avoiding heavy neighbors. If $`H=1`$, both adjacent
prefixes and all $`q-1`$ edges of the chunk are observed, and its
required sum must already agree. This is the sole possible
exception.

At a star with one observed prefix there is at most one short
interval, of length at least $`q+1`$ at an end of the order. It has
an unobserved edge avoiding heavy stars, since $`e+H\le q`$.
No such correction affects a short interval at another star with
one observed prefix by the choice of orders. Stars without observed
prefixes have only a long interval. The corrections therefore
succeed, subject to the single exception just found.

For a given joint outcome of the observed probes and accompanying
probes with consistent tests, choose an ordinary configuration
giving those outcomes by extension. The translations prove that
all scalar readings with those slopes and probe values are in
$`T(U)`$, subject at most to the exceptional charge step. In this
case the two prefixes and $`q-1`$ edges, in all $`r-1`$ flow readings,
determine the real charge by their linear equation. Write $`t`$ for
the endpoint test there. If $`t`$ occurs in none of the probe sets
observed in $`U`$, we can also vary this charge freely in the closed
support. Take one configuration with all tests zero, and another
with just $`t`$ positive. Their observed probe readings and slopes
agree. Their difference yields a translation as before, changing
the exceptional charge by one. All other changes it makes in flow
values are immaterial, since the preceding corrections give every
increment in the kernel of this one charge equation. This argument
also works when the desired probe values themselves contain a
positive test incompatible with $`t`$.

## A visible exceptional charge

Suppose now $`t`$ belongs to an observed probe set. We verify the
charge equation on the support of the localized tables. Call the
$`r-1`$ exceptional flow readings the group $`A_0`$. Every one is
observed at the real star and its accompanying probe omits the
replica of $`t`$. Any of their positive bits forces $`t`$ in the
ordinary configurations, since the prefixes there are a sum
before the charge or negative sum after it and all these edges
meet the real position.

Choose one observation outside $`A_0`$ whose probe contains $`t`$.
There are at most $`K-(r-1)-1=k-1`$ other observations outside
$`A_0`$. Fix all outcomes and expand the chosen observation's
indicator. First consider terms with no flow bit of that
observation. The probe indicator is a test $`e_u`$ or
$`1-\sum_u e_u`$.

* The constant and $`e_t`$ terms together with all the other
  observations are read on the exceptional star and at most
  $`k-1`$ further vertices. Their evaluation is the actual localized
  integral, with the charge at the star given by $`t`$.
* For a term $`e_u`$ with $`u\ne t`$ in that probe, the two tests are
  incompatible. Its contribution with any positive bit in $`A_0`$
  vanishes. This holds for each monomial, since it holds on the
  ordinary supports and for the positive bits of the lifted pin.
  Thus it contributes only when all exceptional scalars and $`t`$
  are zero.

If the chosen observation includes a flow bit, its indicator
multiplies the probe indicator by $`\zeta_f`$ or $`1-\zeta_f`$. All
terms containing $`\zeta_f`$ likewise require $`t=0`$ and all bits in
$`A_0`$ zero, since this flow bit requires its entire accompanying
probe negative. In particular the integrals with $`\zeta_f e_t`$
vanish. These verifications also handle the negative outcome
$`1-\sum_u e_u`$. The constant minus $`e_t`$ in that expansion restricts
the localized integral on the exceptional star to $`t=0`$.

It follows that any joint outcome violating the required charge
equation has weight zero. This finishes the proof of support on
$`T(U)`$ in the sparse case.

## Integer witnesses

We have compatible $`\mathbb Z_{(p)}`$-tables through $`K`$ pinned
to each image pin and supported on $`T`$. For any pin in $`T(P)`$
take a Mal'tsev term on image pins and push the product of their
systems through that term. This gives the required localized
witness. Clear its denominators, obtaining mass prime to $`p`$.

For the other coefficient system take uniform tables on the
members of $`T(P\cup U)`$ extending the pin and project to $`U`$.
These have denominators powers of $`p`$ and commute with
restriction. For groups this follows from subgroup cosets and
for the five sorts from their
[projection and size property](small-templates.md#integer-witnesses-and-binary-encoding).
Only contexts through $`2K`$ are used. Clearing denominators gives
a power of $`p`$ as mass. A Bézout combination yields compatible
integer tables of mass one realizing the pin. Thus $`T`$ through
width $`K`$ passes every step of the [iterated test](fixed-point.md).
This proves the two lower bounds.

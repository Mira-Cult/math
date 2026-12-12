# Unbounded integer cohomological width at arity two

**Theorem.** For every prime $`p`$ there exists a finite $`p`$-group $`G`$
of nilpotence class $`p`$ and order $`n=p^{p(p+1)/2+2p+4}`$ with an
elementary abelian normal subgroup and elementary abelian quotient
for which the following hold.

* The template of all unary and binary subgroup cosets over $`G`$ has
  **integer cohomological width exactly $`p+1`$**. Its operation
  $`xy^{-1}z`$ is Mal'tsev, hence Taylor (it directly satisfies Taylor
  identities). In particular the integer width cannot be bounded in
  terms of arity alone. Along this family the lower bound is of
  order $`\sqrt{\log n/\log\log n}`$.
* The full coset language through any arity bound $`r\ge2`$ has
  **saturated integer affine level exactly $`p`$**, in the convention
  $`\lambda_{\mathbb Z}(G,r)`$ of [Gkantzounis](../references.md#gk).
  Thus the [class bound](nilpotent.md) and
  [elementary quotient bound](elementary-quotient.md) are both sharp.

There is one unsatisfiable instance for each $`p`$. In addition to the
saturated lower data we construct a common family of locally legal maps
through width $`p`$, with surjective restrictions and a separate system
of compatible signed integer tables for **every** pin in the family.
The [fixed-point argument](fixed-point.md) then applies at that width
and below. The group varies with $`p`$, as it must by the
[Taylor upper bound](taylor-bound.md).

A finite diagram has vertices with finite nonempty alphabets and
arrows given by maps of alphabets. As in the [class-three example](class-three.md),
we convert the diagram into unary and binary group coset constraints.
The obstruction in degree $`p`$ is a permutation sum on disjoint events.
The lower data use signed weights. The extra level on original variables
uses [completion of facet tables](prime-facets.md). The same construction
gives [polynomial-size templates](small-templates.md) when only a
Mal'tsev operation is required. Put

```math
k=p-1,\qquad R=\mathbb Z_{(p)},\qquad (z)_h=z(z-1)\cdots(z-h+1),
 \qquad (z)_0=1.
```


## Probe diagram

Put $`m=2p-1`$ and $`d=4p-1`$. Use $`m`$ colors $`i\in[m]`$.
Each color has $`m`$ replicas $`j`$, each with $`m`$ settings $`a`$. A test $`(j,a)`$
at color $`i`$ has a Boolean
event $`e_{ija}`$. At one color choose a set $`J`$ of tests with at most
one test per replica. Its **probe** vertex has alphabet

```math
D_{i,J}=\{0\}\cup J .
```

Outcome $`t\in J`$ means that event $`t`$ occurs, and outcome $`0`$ means
none occurs. Include all such vertices and all arrows forgetting
tests, sending a forgotten outcome to $`0`$. In particular tests
from distinct replicas of the same color can be read together as
mutually exclusive events.

Add the following formal matching systems. Their row, column and
edge alphabets and arrows are specified just below.

* For each color $`i`$ and pair of distinct replicas $`j,j'`$ use a
  matching with $`m`$ real rows indexed by settings of $`j`$, $`m`$ real
  columns indexed by settings of $`j'`$, and $`d`$ dummy rows and $`d`$
  dummy columns. Real positions are active according to their tests
  and dummies are always active. Permit all edges except real to
  real edges. Use a copy of the local vertices for every probe set
  $`J`$ at that color involving neither $`j`$ nor $`j'`$, including the
  empty probe set. The same matching is read in these copies.
* One normalization matching has all settings of replica $`1`$ at
  every color as real rows, $`d-1`$ dummy rows and $`d`$ dummy columns.
  There are no real columns. All edges are permitted. There are
  no accompanying tests.

For each matching and allowed accompanying $`J`$, form the following
vertices. Use the one-point alphabet $`\{0\}`$ in place of the
accompanying probe for the normalization matching.

1. A row vertex specifies an outcome $`o`$ of the accompanying probe
   and either one permitted incident edge or the inactive symbol.
   A dummy cannot be inactive. If $`o\ne0`$, the chosen edge cannot
   involve a real endpoint. Use the same rule at each column.
2. Each permitted edge has a Boolean vertex together with the same
   accompanying outcome $`o`$, with the Boolean value $`1`$ excluded
   when $`o\ne0`$ and the edge has a real endpoint.
3. Include the arrows from rows and columns to the corresponding
   incident edges reporting whether that edge was chosen and retaining
   $`o`$. Include arrows to the accompanying probe forgetting the
   local information. From each real row or column include the
   arrow to the probe enlarged by that endpoint test. Report that
   test when active and $`o`$ otherwise. For the normalization
   matching the target is the singleton-test probe at the relevant
   color.

Finally add a common one-point vertex with arrows to it from all
vertices. These instructions define finite alphabets and maps. No
global matching is required to define a vertex or an arrow.

## Ordinary supports

We give outcome indicators in a commutative $`R`$-algebra and a linear
evaluation of their products. Take Boolean idempotents $`e_{ija}`$,
with products zero between tests of distinct replicas of the same
color. For each permitted matching edge $`(r,s)`$ use a Boolean
idempotent $`z_{rs}`$, indexed also by the matching. Distinct edges of
one matching sharing an endpoint have product zero. Write $`a_r,a_s`$
for the active indicators of their endpoints, $`1`$ on dummies and
the respective $`e`$ on real positions. Impose $`z_{rs}a_r=z_{rs}a_s=z_{rs}`$.
Use the same variables for the copies with accompanying probes.

The outcome indicators of a probe are the corresponding $`e`$ and
$`1-\sum_{t\in J}e_t`$. Denote them by $`d_o`$. At a row use
$`d_o z_{rs}`$ for an edge and $`d_o(1-a_r)`$ for inactivity. Use
the analogous rule at columns. At an edge vertex use $`d_o z_{rs}`$
and $`d_o(1-z_{rs})`$. Excluded terms are zero by the imposed
relations, since an accompanying test is from a different replica.
Within each vertex the indicators are pairwise orthogonal and
idempotent.

For any set $`U`$ of at most $`2p`$ vertices let $`S(U)`$ be the
choices of outcomes whose indicators can simultaneously equal one
in a Boolean assignment subject only to those monomial relations.
Concretely an outcome requires or forbids its tests and possibly an
edge. A nonzero probe outcome requires the indicated test. A zero
probe outcome forbids the listed tests. An edge choice requires that
edge and hence its active endpoints, whereas inactivity forbids the
endpoint test. At an edge vertex the reported bit requires or forbids
that edge. These conditions are consistent exactly when no required
edges or tests conflict or are forbidden, since all remaining bits
can be zero. No other matching conditions are imposed. Every visible
arrow is respected.

Restriction is onto. Add one vertex. Choose the accompanying probe
outcome according to currently required tests, and the answer to an
edge query according to already required edges. At a row or column
keep the required edge if present. Leave a real position inactive if
its test is not required. Otherwise, for an active position without a
required edge, take an edge to a free dummy on the other side, avoiding
forbidden edges. At most $`2p-1`$ choices are excluded by the previously
required and forbidden edges, fewer than the $`d-1`$ available dummies.
A nonzero accompanying outcome precludes active real endpoints in
this matching. Thus all exclusions are respected and $`S`$ is nonempty
with the asserted extensions.

## Pinned tables over the integers localized at p

Fix any pin on $`P`$, $`|P|\le p`$, in $`S(P)`$, including the empty pin.
The tables here have arity at most $`k=p-1`$. We require point masses
on every subset of the pin within this range.
Enforce its event literals, including the active endpoints of its
required edges. In each matching preselect those required edges.
For a forbidden edge not yet excluded by a preselection, match its
dummy endpoint to a free dummy on the other side, avoiding all
forbidden edges. Every edge has a dummy endpoint. In all, each pinned
vertex gives at most one required or forbidden edge, so this takes at
most $`p`$ preselected edges in any one matching. Pad to exactly $`p`$
edges in each by choosing further disjoint dummy pairs. There are
at least $`d-1`$ dummies on either side, more than the total exclusion
from fewer than $`p`$ selected edges and at most $`p`$ forbidden edges.
Set these preselected edges to one and all other incident edges
to zero. This introduces no new active real endpoints.

A color with a required test can have required tests in just one
replica. Set all tests in its other replicas to zero. There are
at least $`m-p=k`$ colors with no required test. Choose exactly
$`k`$ of them to have formal variables $`X_i`$, commuting with
$`X_i^2=0`$ over $`R`$. Put $`X_i=0`$ on the other colors. In every
replica not already set to zero, retain exactly $`k`$ free settings
and set the other free ones to zero. There are at least $`m-p=k`$
free settings because each pinned vertex specifies at most one
test per replica, including
edge endpoints. Accompanying probes always omit both endpoint
replicas. Write $`u`$ for the number of fixed ones in the replica.

For subsets $`S`$ of the chosen colors use the linear functional

```math
\ell\Big(\prod_{i\in S} X_i\Big)=1/(k)_{|S|}.
```

Then $`\ell(1)=1`$ and

```math
\ell\big((\sum_i X_i)P'\big)=\ell(P')
       \qquad(\deg P'\le k-1),                                  \tag{1}
```

since a square-free monomial on $`S`$ with $`|S|<k`$ has $`k-|S|`$
contributing indices. All denominators here are units in $`R`$.

Define $`\Phi`$ on monomials of the test indicators, with values in the
square-zero-variable algebra. Substitute the fixed values first,
reduce repetitions by idempotence, and give zero to any conflict.
For $`h`$ distinct free settings in a replica of color $`i`$ use

```math
(X_i-u)_h/(k)_h.
```

Multiply over colors. When there is a free replica with fixed ones,
all other replicas of that color have been set to zero. When two
different replicas have free settings, positive-degree factors from
each are scalar multiples of $`X_i`$ and their product is zero. Thus
the rule respects all test relations. It gives

```math
\Phi\big((\sum_a e_{ija})P'\big)=X_i\Phi(P')                    \tag{2}
```

when $`P'`$ uses at most $`k-1`$ distinct free settings of that replica.
Indeed for $`h`$ already present, fixed ones, repetitions and new
settings contribute $`u,h,X_i-u-h`$ times the prior value. For an
already zero replica, or when another replica of that color is used,
both sides vanish.

Evaluate a product of at most $`k`$ outcome indicators by expanding in
monomials after the substitutions. Reduce repetitions and give
conflicts value zero. Replace all remaining selected edges by their
active endpoint indicators. Apply $`\Phi`$ and, for each matching with
$`h`$ distinct selected **free** edges, divide by

```math
(d-p+X_i)_h\quad\text{for a matching of color }i,\qquad
 (d-p)_h\quad\text{for the normalization matching}.
```

These are units since $`h\le k=p-1`$ and $`d-p\equiv-1\pmod p`$.
Finally apply $`\ell`$. This rule respects the listed monomial
relations. Repetitions are reduced, conflicting edges and events
give zero, and the edge already contributes its endpoints. In
particular a conflicting pair of outcome requirements gives zero
after expansion, including a forbidden event forced by an edge.
Use the resulting evaluation as the table entry for each list of
at most $`k`$ vertices. It is supported on $`S`$.

We check the row and column sum identities needed for these tables.
With a product of at most $`k-1`$ other outcome indicators as tester,

```math
\sum_s z_{rs}=a_r,\qquad \sum_r z_{rs}=a_s                      \tag{3}
```

hold under evaluation. For a matching with an accompanying probe one
may also multiply by any $`d_o`$ from that probe. Expand the testers
into monomials. Each previous vertex contributes at most one setting
in any given replica after endpoints have been included. Accompanying
probes exclude the endpoint replicas, and each edge has at most one
real endpoint. Each previous vertex touches at most one color,
including its matching divisor. A normalization-matching vertex
touches at most the color of its single selected real endpoint.

For a preselected row (3) holds literally. If the row has a
selected edge among the testers it holds by the monomial relations.
Otherwise let $`h`$ count the distinct free edges in this matching
selected by the testers. The available new columns exclude those
$`h`$ and the $`p`$ preselected ones. Their active
sum in the numerator, after including $`a_r`$, contributes
$`d-p+X_i-h`$ by (2) for a color matching. Indeed each already used
column contributes one since the tester already includes its active
indicator. Any forbidden real-real edge contributes zero. The
bound in (2) holds at the column replica even with $`a_r`$ and
$`d_o`$ included. This cancels the extra denominator when $`h`$ becomes
$`h+1`$. The column proof is identical. In the normalization matching
the same row proof just uses $`d-p-h`$. At a column the available row
sum instead gives $`d-p-1+\sum_i X_i-h`$ by (2). Directly before this
sum is applied, the product involves at most $`k-1`$ colors,
including all denominators, since the new column is dummy. Thus (1)
replaces $`\sum_i X_i`$ by $`1`$ in the final evaluation, as needed.
This proves (3).

All outcome sums consequently give one under the allowed testers.
The arrows to edge vertices use (3) for the absent-edge outcome,
and those reporting activity use (3) and the exclusion of other
replicas' events upon activity. All probe-forgetting arrows use
literal sums of indicators. Thus replacing one slot by its arrow
pushforward gives the same table. Orthogonality and idempotence
within a vertex give the duplication laws. The remaining coordinate
laws follow by commutativity and marginalization. We have saturated
level-$`k`$ tables of mass one over $`R`$. The entries at the
subsets of the pin of size at most $`k`$ give the desired point masses.
Each required outcome indicator there is one after the substitutions, and conflicting
choices give zero.

## The binary group instance

Take $`A=\mathbb F_p[T]/T^p`$ and $`B=\mathbb F_p[T,U]/(T,U)^p`$,
written additively. Let

```math
K=A\rtimes\mathbb F_p,
 \qquad J=B\rtimes\mathbb F_p^2,
```

with actions by multiplication by $`\exp(sT)`$ and
$`\exp(sT+tU)`$ respectively. Use the polynomial
$`\exp(z)=\sum_{j=0}^{p-1} z^j/j!`$. On positive-degree elements
$`\exp(z+z')=\exp(z)\exp(z')`$ since terms of degree at least $`p`$
vanish. The displayed actions therefore define finite $`p`$-groups.
All commutators lie in the positive-degree ideal of the module,
and further commutation raises that degree by at least one, so both
groups have class at most $`p`$. In $`K`$ the $`(p-1)`$-fold commutation
of $`1\in A`$ with a generator of the acting group has leading term
$`\pm T^{p-1}`$, so the class is exactly $`p`$.

For $`\lambda\in\mathbb F_p`$ we have homomorphisms

```math
\pi_\lambda:J\to K,\qquad
 (F(T,U),s,t)\mapsto(F(T,\lambda T),s+\lambda t)
```

and $`\pi_\infty`$ by $`(T,U)\mapsto(0,T)`$ and $`(s,t)\mapsto t`$.
In particular for any element of $`J`$ the coefficient at $`T^{p-1}`$ of the
module part of $`\pi_\lambda`$ is a polynomial in $`\lambda`$ of degree at most
$`p-1`$, with leading coefficient at $`\lambda^{p-1}`$ given by the
$`T^{p-1}`$ coefficient of $`\pi_\infty`$.

At each vertex $`D`$ of the probe diagram and for every pair of
functions $`a,b:D\to\mathbb F_p`$, use a variable

```math
g(a,b)=(V(a,b),s(a,b))\in K .
```

For an arrow $`\alpha:D\to E`$, impose
$`g_E(a,b)=g_D(a\circ\alpha,b\circ\alpha)`$ for all pairs on $`E`$. Impose the following additional restrictions inside each vertex.

1. For $`a,b,b'`$ require the triple at $`(a,b),(a,b'),(a,b+b')`$
   to belong to
   $`\{((u,s),(v,s),(u+v,s)):u,v\in A,s\in\mathbb F_p\}`$.
   This is a subgroup since the actions on the two summands agree.
   Thus $`V(a,b)`$ is linear in $`b`$ over the prime field.
2. For $`a,h,b`$ take a new variable $`j\in J`$, requiring
   $`\pi_\lambda j=g(a+\lambda h,b)`$ for every $`\lambda\in\mathbb F_p`$
   and $`\pi_\infty j=g(h,b)`$.
3. Put $`w_0=(1,1)\in K`$. For each subset $`E\subseteq D`$ let
   $`w_E=g(1_E,1_E)`$. Require $`w_E\in H=\langle w_0\rangle`$,
   $`w_D=w_0`$ and $`w_{E\cup F}=w_E w_F`$ for disjoint $`E,F`$.
   The multiplication graph on $`H`$ is a subgroup since $`H`$ is cyclic.

These constraints have a canonical assignment for **each single label**
$`d\in D`$, namely $`g(a,b)=(b(d),a(d))`$ and
$`j=(b(d),a(d),h(d))`$ with constant module polynomial. All arrow
equalities are satisfied on compatible labels.

Both ternary subgroups are graphs over the first two arguments.
Replace them by a variable in $`K^2`$ with its admissible subgroup
restriction, the two coordinate projections and the graph of
the output homomorphism on that subgroup. Thus only binary and unary
cosets occur. Every variable, including each such auxiliary, still
reads a function of one diagram vertex. All sorts embed as subgroups
of

```math
G=J\times K^2,\qquad |G|=p^{p(p+1)/2+2p+4}.
```

Use these subgroup images as unary constraints and embed the binary
graphs and pins accordingly.

## The obstruction modulo p

Suppose a solution exists. For every $`b`$, put
$`L_b(a)=[T^{p-1}]V(a,b)`$. This function of $`a`$ is a polynomial of
total degree at most $`p-1`$. Indeed along every line $`a+\lambda h`$
its leading coefficient at $`\lambda^{p-1}`$ is $`L_b(h)`$ independently
of $`a`$, by the constraints involving $`J`$. Write $`L_b`$ uniquely as a polynomial
in the coordinates of $`a`$ of degree at most $`p-1`$ in each variable,
using interpolation on $`\mathbb F_p`$. If a monomial $`a^\alpha`$ of
nonzero coefficient has $`|\alpha|>p-1`$, choose $`\beta\le\alpha`$
with $`|\beta|=p-1`$. In the reduced coefficient of $`\lambda^{p-1}`$
in $`L_b(a+\lambda h)`$ the monomial $`a^{\alpha-\beta}h^\beta`$
has nonzero coefficient, since $`\binom{\alpha}{\beta}`$ is nonzero
modulo $`p`$. No other expansion term can contribute to that monomial,
even after reducing powers of $`\lambda`$ as functions on $`\mathbb F_p`$,
since the displayed exponents already identify $`\alpha`$ and $`\beta`$,
and each exponent of $`a,h`$ is below $`p`$. This contradicts independence
of $`a`$.

Define the natural multilinear tensor

```math
F(a_2,\ldots,a_p,b)=
 \sum_{S\subseteq\{2,\dots,p\}}
 (-1)^{p-1-|S|} L_b\left(\sum_{i\in S}a_i\right).
```

It is linear in $`b`$ and symmetric multilinear in the other $`p-1`$
arguments. Indeed the alternating sum retains only polynomial terms
involving every $`a_i`$, necessarily once each. The same computation
shows that one can add an arbitrary common offset inside $`L_b`$
without changing the value. The tensor commutes with arrow pullback
by equality of the $`g`$ variables.

Write $`w_E=w_0^{m_E}`$. Here $`H`$ is cyclic of order $`p^2`$, since for
$`z=\exp(T)-1`$ and $`m\ge0`$ the module part of $`w_0^m`$ equals

```math
\sum_{j=0}^{m-1}(1+z)^j
   =\sum_{l=1}^{p}\binom{m}{l}z^{l-1}.
```

In particular $`w_0^p=(T^{p-1},0)`$. The $`m_E`$ are additive modulo
$`p^2`$ and $`m_D=1`$. Reduction modulo $`p`$ defines a normalized linear
functional $`\mu`$ on the functions of each diagram vertex, natural
under all arrows. On indicators its values are $`m_E\bmod p`$.

Let $`e_1,\dots,e_p`$ be indicators of pairwise disjoint events.
Taking the alternating sum over all subsets $`S\subseteq[p]`$ of
$`L_{\sum_{i\in S}e_i}(\sum_{i\in S}e_i)`$ gives

```math
\sum_{i=1}^p F(e_1,\dots,\widehat e_i,\dots,e_p,e_i)
      =\prod_{i=1}^p \mu(e_i).                                    \tag{4}
```

For the left side use linearity in the distinguished argument, then
the offset independence just proved. For the right side lift the
$`m_{E_i}`$ to nonnegative integers and evaluate $`w_0`$ to the sum of
the selected exponents. In the preceding binomial formula, by taking
coefficients in $`\prod_i((1+Y)^{m_{E_i}}-1)`$, the alternating sum
kills every $`l<p`$ and gives $`\prod_i m_{E_i}`$ at $`l=p`$. The coefficient
of $`T^{p-1}`$ in $`z^{p-1}`$ is one.

### Matching contradiction

We use only symmetry in the first $`p-1`$ arguments of $`F`$ and
linearity in the last. Fix one color $`i`$. Take $`p-1`$ distinct
replicas, choosing one test in each as the accompanying probe $`J`$.
For any other replica $`j`$ consider the sum

```math
\sum_{a=1}^m F((e_t)_{t\in J},e_{ija}),
```

where each term uses the probe containing all the indicated tests.
This sum is the same for every $`j`$ outside $`J`$. Indeed compare $`j,j'`$
using the matching between them with the accompanying probe $`J`$.
At a row evaluate $`F`$ on the fixed test indicators and, in the last
slot, the active indicator. The sum over incident edge indicators
equals this evaluation by linearity, since an active row selects one
edge. The individual edge evaluations are identical at the corresponding
row and column by the arrows to the joint edge vertex. Thus summing
over all rows equals summing over all columns. The $`d`$ dummies on
either side give identical contributions by the arrows to the
accompanying probe. The real terms are the desired sums by the arrows
to enlarged probes. The same argument with $`\mu`$ in place of $`F`$ and
no accompanying tests gives a common setting sum
$`x_i=\sum_a\mu(e_{ija})`$ independent of $`j`$.

Now sum (4) over every $`p`$-subset of the $`2p-1`$ replicas and over
all their settings. Each list of $`p-1`$ nondistinguished tests
contributes $`p`$ identical setting sums on the left, giving zero.
Thus $`\binom{2p-1}p x_i^p=0`$. The binomial coefficient is one
modulo $`p`$ by expanding $`(1+Y)^p(1+Y)^{p-1}`$, so $`x_i=0`$.
But summing active indicators in the normalization matching gives
$`\sum_i x_i+(d-1)=d`$, a contradiction.

## Integer witnesses on one common family

Consider all new variables as well as the vertices for the constraint
tables in the [saturated diagram](nilpotent.md#from-tables-to-a-functional).
Every one reads a function of a **single** old diagram vertex. This
is clear for the variables from the canonical assignment, and all
rows except the equalities along arrows use only one old vertex.
For such an equality use its source to read both entries, since
the target label is determined by the source label.

For each context $`U`$ of at most $`2p`$ new vertices, take the image
of $`S`$ on the old vertices being read. This preserves nonemptiness
and surjectivity of restrictions by extending preimages. The tuples
satisfy all visible constraints on variables and all visible
projection arrows between tuple and variable vertices. The latter
uses the old arrow laws. For any pin in these images on at most $`k`$
vertices, lift it to a pin on the corresponding old vertices. Push
its localized tables forward. They are compatible and obey the
saturated arrow laws, since a new projection reads either the same
old vertex or the image under an old arrow.

At each $`U`$ take $`T(U)`$ to be the closure of this image under
$`xy^{-1}z`$ coordinatewise. For a tuple vertex use its ambient
product group. Every $`T(U)`$ is a subgroup coset since translating
one element to the identity gives a subgroup. The tuple domains,
all visible coset constraints and the projection arrows remain
satisfied. Restrictions are still onto by lifting every input of
an expression separately.

Fix $`t\in T(P)`$ with $`|P|\le k`$. Express it by that operation on a
finite list of image pins. Push the product of their localized
witnesses through this expression to obtain a compatible witness
on $`T`$ through width $`k`$ pinned to $`t`$. This also preserves the
diagram arrow laws on lists of length at most $`k`$ since each projection
commutes with this operation. Clearing denominators yields integer tables of
mass $`N`$ prime to $`p`$, pinned to $`N\delta_t`$.

For a second system, take the uniform distribution on the members
of $`T(P\cup U)`$ restricting to $`t`$, then project to the observed
list on $`U`$. The fibers are nonempty cosets of $`p`$-groups. Maps
between them under restriction are onto with equally sized fibers.
Thus these distributions are compatible and pinned with denominators
powers of $`p`$. They also satisfy the diagram arrow laws. To replace
one vertex by its arrow image, use the uniform distribution for the
union with both vertices and $`P`$, involving at most $`2k+1`$ vertices.
Its support satisfies that arrow. Clear denominators to obtain
integer tables of mass $`p^a`$ pinned to $`p^a\delta_t`$. A Bézout
combination gives a witness of mass one at the arbitrary pin $`t`$.

For saturated level $`k`$ take the empty-pin witness on the entire
diagram. For cohomological consistency keep just the variable vertices.
[Facet completion](prime-facets.md) extends the argument to width
$`p`$ on these vertices, with a separate integer witness at every
surviving pin. This completes both lower bounds.

The [class bound](nilpotent.md) gives saturated level $`p`$.
For the integer cohomological upper bound reduce an empty-pin
witness modulo $`p`$. In the [block bound](block-magnus.md) the degree
$`D`$ is at most $`p`$, since $`\exp G`$ divides $`p^2`$, the commutator
subgroup has exponent dividing $`p`$ and the class is at most $`p`$.
Thus width $`2+p-1=p+1`$ suffices. $`\square`$

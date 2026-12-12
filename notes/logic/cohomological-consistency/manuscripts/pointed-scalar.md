# Exact width for a prescribed mass on elementary abelian groups

**Theorem.** On a nontrivial finite elementary abelian $`p`$-group
take $`x_1+\cdots+x_{r-1}=x_r`$ and all singletons for $`r\ge3`$.
One may add arbitrary subgroup cosets of arity at most $`r`$. Fix
an abelian coefficient group $`M`$ and an element $`u`$ of finite
[$`p`$-height](pointed.md) $`h`$, that is, $`u\in p^hM\setminus p^{h+1}M`$. Use
the [iterated test](fixed-point.md) requiring for each pin a compatible family of
$`M`$-tables concentrated with weight $`u`$ on that pin.

Put $`d=\min(\lceil r/2\rceil,p)`$. The least sufficient width equals
$`r+t`$, where

```math
t=\begin{cases}
 \min\{d(m-1)+b:m\ge1,\ b\ge0,\ m+v_p((m+b)!)\ge h+1\},&d<p,\\
 (p-1)h,&d=p .
 \end{cases}                                                     \tag{1}
```

The minimum ranges over integers. The upper bound uses just the
empty pin and local legality. The lower bound has integer tables of
mass $`p^h`$ for every pin on one common support family. In particular
it applies to every mass in $`p^h M`$.

For $`d<p`$ the minimum need only consider $`m+b\le dh+1`$
by comparison with $`m=h+1,b=0`$. Its asymptotic slope in $`h`$ is $`d(p-1)/p`$.
Indeed $`v_p(n!)=n/(p-1)+O(\log(n+1))`$ by summing
$`\lfloor n/p^i\rfloor`$ over $`i\ge1`$. Taking $`b=0`$ gives the
upper estimate. Conversely for each eligible pair,

```math
(p-1)(h+1)\le pm+b\le(p/d)(dm+b).
```


For the upper bound use a basis of the underlying group, writing
each coset as a system of scalar affine equations. Each scalar
coordinate can be read from its group label, and each row still
costs at most $`r`$ labels. For the lower bound it suffices to give
prime-field examples using only addition and singletons. Embed by
a linear injection, pushing the support family and its tables
forward. A solution would give one over the prime field by a
linear retraction.

## Shifted factorial estimate

Assume $`d<p`$, and take a contradiction on the scalar equations over
$`\mathbb F_p`$. Choose integer row residuals $`Q_i`$, each the sum
of unary functions and constants on its row, vanishing modulo $`p`$ on the
legal tuples and summing identically to a fixed integer $`c`$ prime
to $`p`$. Indeed a field contradiction is a weighted sum of rows.
Lift the resulting row coefficients to integers, adjusting one
incidence per variable so each coefficient sum is exactly zero.

Write $`Q_i`$ using its lifted scalar coefficients and representatives
of the scalar values. Thus a term for each variable may be treated
as a unary function of the original group label.

For each $`i`$ and $`l\ge1`$, on legal tuples write

```math
Q_i^l=p^l B_{i,l}.
```

Use global integral extensions of $`B_{i,l}`$ that are sums of tests
of scope at most $`d`$ for $`l=1`$ and $`r`$ for $`l\ge2`$. For the
first assertion split $`Q_i=A+B`$ in halves of scope at most $`d`$.
Use $`(A-\widehat A)/p+(B+\widehat A)/p`$, taking the second numerator
with $`\widehat A`$ computed from $`-B`$ by a fixed residue convention.
For the second assertion extend by zero off the legal row.

Fix an eligible pair $`m,b`$ attaining (1). Put $`n=m+b`$,
$`t=d(m-1)+b`$, and work at width $`r+t`$. Let $`L`$ be
pairing with any compatible witness of mass $`u`$. We may pair with
sums of tests of scope at most $`r+t`$ using the individual marginals.
This is well defined by expanding in the usual tensor basis of
constants and nondefault indicators. Since $`n\le t+1`$,

```math
c^n u=L\big((\textstyle\sum_i Q_i)^n\big).
```

Group this expansion by multiplicities $`a_i`$ on the rows.
We prove that after multiplying by a further fixed power of $`c`$
every grouped term lies in $`p^{h+1}M`$.

Process whole groups of $`a_i>0`$ copies from this term, replacing
$`Q_i^{a_i}`$ by $`p^{a_i} B_{i,a_i}`$, until the number $`P`$ of
processed copies first reaches or exceeds $`m`$. This is valid
by row legality. Before each step, with $`P<m`$ processed, the cost
of all other groups outside the current row is at most

```math
dP+n-P-1\le t.
```

Put $`v=\sum_{i\ \mathrm{processed}} v_p(a_i!)`$. The processed
extensions together cost at most $`dP-dv`$. Indeed for $`l\ge2`$
one has $`v_p(l!)\le l-2`$ since $`p`$ is odd, and the scope of
$`B_{i,l}`$ is at most $`r\le 2d`$.

Write the remaining $`Q_i`$ as sums of unaries and constants and
expand their powers by the multiplicities $`e_{ij}`$ on these
summands. Put $`\delta=\sum_{ij}v_p(e_{ij}!)`$. The remaining scope
is at most $`n-P-(p-1)\delta`$, since each positive multiplicity
$`e`$ uses at most one position and $`(p-1)v_p(e!)\le e-1`$.
Together the two multinomial expansions and the row factors
already supply valuation

```math
P+v_p(n!)-v-\delta .
```

For any further shortage append
$`D=\max(0,m-P+v+\delta)`$ factors of $`c`$, replacing them one at a
time by $`\sum_i p B_{i,1}`$ under the pairing. If $`D>0`$, the
largest tester cost outside the new row is at most

```math
\begin{aligned}
  dP-dv+n-P-(p-1)\delta+d(D-1)
   &=d(m-1)+n-P+(d-p+1)\delta\\
   &\le t,
\end{aligned}
```

using $`d<p`$ and $`P\ge m`$. Thus the appended substitutions are valid,
and the final valuation is at least $`m+v_p(n!)\ge h+1`$. Extra
powers of $`c`$ may be kept as constants to use a common exponent.
This gives $`c^N u\in p^{h+1}M`$, contradicting the height by
coprimality. No cancellation of a factor $`p`$ in $`M`$ is needed.

## A cyclotomic identity for $`d=p`$

Take the same lifted contradiction, writing $`q_C`$ for its residual
on row $`C`$. Pairings for integer-valued functions extend to functions
over any ring $`A`$, with values in $`A\otimes_{\mathbb Z}M`$, by the
same tensor basis argument.

Work in $`A=\mathbb Z[X]/(1+X+\cdots+X^{p-1})`$ with $`x=X\bmod (1+X+\cdots+X^{p-1})`$ and $`\pi=x-1`$. Then $`x^p=1`$,
$`\pi^{p-1}\in pA`$ by binomial expansion, and $`A`$ is free with
basis $`1,\pi,\ldots,\pi^{p-2}`$. Write $`F_a=(x^a-1)/(x-1)`$
for the geometric sum evaluated **after** division in Laurent
polynomials, for every integer $`a`$. In particular $`F_a=0`$ for
$`p\mid a`$ and $`F_a\equiv a\bmod\pi`$.

Set $`N=(p-1)h+1`$. Order the rows and telescope

```math
F_c=\sum_C x^{\sum_{D<C} q_D} F_{q_C}.
```

Modulo $`\pi^N`$ each prefactor is a sum of functions on at most
$`N-1`$ variables. Indeed expand every factor $`x^a`$ for a unary
summand $`a`$ as $`1+\pi F_a`$. Thus the identity can be paired at
width $`r+N-1`$ using $`A/(\pi^N)`$. Each summand integrates to
zero by legality on $`C`$. By the defining relation at $`x=1+\pi`$ we
have $`p\in\pi A`$.
Hence $`F_c`$ is a unit modulo $`\pi^N`$, giving $`1\otimes u=0`$ in
$`(A/\pi^N A)\otimes M`$. This is impossible. The constant coordinate
of every element of $`\pi^N A\subseteq p^h\pi A`$ in the displayed
basis is divisible by $`p^{h+1}`$. Taking that coordinate modulo
$`p^{h+1}`$ and tensoring would give $`u\in p^{h+1}M`$.

## Signed choices of subsets

The rest of the proof constructs the lower examples. We use
an elementary fact twice. Write $`V_j`$ for the vector space with
basis the $`j`$-subsets of a fixed $`N`$-set, over the prime field.
For $`l<j`$ let $`D_l:V_j\to V_l`$ sum over all $`j`$-subsets containing
the given $`l`$-subset. The common kernel $`P_j`$ of these maps is
spanned by the signed choices of one element from each of $`j`$
disjoint ordered pairs. The sign flips on switching a choice.
Here is an induction proving this over every field. For $`N<2j`$
the kernel is zero, since inclusion-exclusion on the complement
of a $`j`$-set recovers its coefficient from lower sums. For
$`N\ge2j`$, entries containing the last point form, on removing it,
an array of this type on $`(j-1)`$-subsets. Expand by induction,
starting at $`j=0`$ with the empty choice. Each summand uses only
$`2j-2`$ other points, leaving a spare to pair with the last point.
Subtract and induct on $`N`$. The indicated signed choices themselves
have all lower sums zero.

## A homogeneous polynomial

There exists a homogeneous polynomial $`F`$ of degree $`p`$ over
$`\mathbb F_p`$ in $`r`$ variables such that

```math
\sum_{i=1}^r \partial_i F=0,\qquad F(\mathbf1)=1,
```

and every monomial involves at least $`d`$ distinct variables.

Begin with $`X_1^p`$. For $`s=1,\ldots,d-1`$ successively eliminate
all monomials with support size $`s`$ by subtracting homogeneous
polynomials of degree $`p`$ in differences $`X_i-X_j`$. This preserves
both displayed identities. At the start of a step all smaller
supports already vanish.

Fix the variables $`X_{w_1},\ldots,X_{w_v}`$ with exponents
$`a_1,\ldots,a_v\ge2`$ in such a monomial. The other $`l=s-v`$
variables occur linearly. Their coefficients form an array on
$`l`$-subsets of the remaining $`r-v`$ indices. If $`l>0`$, its sums
over supersets of every $`(l-1)`$-subset vanish by the derivative
identity. Indeed the coefficient with just these $`l-1`$ linear
factors in the derivative sum can only come from differentiation
in a fresh variable, since supports of size below $`s`$ vanish.
All lower sums then vanish too, by successive summation since
$`l<p`$. By the subset fact the array is a linear combination of
the coefficients of products of $`l`$ differences on disjoint pairs
among these indices. For $`l=0`$ use the empty product.

Multiply each such product by

```math
\prod_{j=1}^{v}
        (X_{w_j}-X_{b_{j-1}})^{a_j-1}(X_{w_j}-X_{b_j}),
```

using $`v+1`$ distinct fresh indices $`b_0,\ldots,b_v`$. There is
room since $`r\ge2s+1`$. If a term omits $`X_{w_j}`$, both adjacent
auxiliaries $`X_{b_{j-1}}`$ and $`X_{b_j}`$ occur. Every nonempty set
of omissions thus uses more auxiliaries than omissions, by the
path of adjacent indices. Consequently no term has support below
$`s`$, and the terms with support exactly $`s`$ are precisely those
retaining all the specified powers $`X_{w_j}^{a_j}`$. Subtraction
with the required coefficients eliminates the array without
affecting any other part at this support size. This proves the
polynomial assertion.

As a formal polynomial in $`t`$, $`F(X+t\mathbf1)`$ has zero derivative
and degree at most $`p`$. Hence

```math
F(X+t\mathbf1)=F(X)+t^p .
```

In particular setting all but fewer than $`d`$ variables of $`F`$ equal
to one gives the constant polynomial one. Indeed put $`t=1`$ and
let $`X`$ vanish outside the retained set. Reading coefficients,
the exponent vectors of $`F`$ carry a signed field measure of mass
one whose projections to fewer than $`d`$ positions are concentrated
at the zero vector. Every exponent vector $`\alpha`$ used has
$`0\le\alpha_i\le p-1`$ and $`\sum_i\alpha_i=p`$ over the integers,
since $`d\ge2`$. Lift the weights to integers of sum one, adjusting
one coefficient by a multiple of $`p`$ if necessary.

## An ordinary source core

Start at a vertex with $`r`$ outgoing edges. On edge $`i`$ use the
count $`\alpha_i`$ as its prime-field label. Split that edge by a
full binary tree into $`p-1`$ outgoing ports, that is, external
half-edges. If $`p=2`$, use the edge itself as a port. Put one on
the first $`\alpha_i`$ ports and zero on the rest, using on each
internal edge the sum of its descendant ports. Give each splitting
vertex $`r-3`$ further ports labeled zero. Thus every vertex has
degree $`r`$ including ports. Every nonempty set of $`b`$ vertices
has at least $`rb-2(b-1)\ge r`$ boundary positions counting ports,
since the core is a tree.

This defines an integer signed measure $`\beta`$ of mass one on
flows in the ordinary core. Every flow has zero net outflow at
each vertex, since the central sum is $`p`$ as an integer. Exactly
$`p`$ ports have label one, all others zero. Every position, including every
internal edge, reads at most one exponent. Thus on fewer than
$`d`$ positions the marginal of $`\beta`$ agrees modulo $`p`$ with
the point at the zero flow.

## A signed permutation measure

Write $`(x)_j=x(x-1)\cdots(x-j+1)`$, with $`(x)_0=1`$.
Fix a positive integer $`J`$ and take $`N\ge 2J`$ with
$`N\equiv-1\pmod{p^z}`$ for $`p^z>J`$. Then every $`\binom Nj`$
for $`0\le j\le J`$ is a $`p`$-unit. Indeed
$`v_p((N)_j)=v_p(j!)`$ by comparing the successive factors with
$`-1,-2,\ldots,-j`$.

There is a signed measure $`\kappa`$ of mass one on permutations of
the $`N`$ letters, with coefficients in $`\mathbb Z_{(p)}`$, such that
every set of $`j\le J`$ letters has uniform image among $`j`$-subsets.
This concerns unordered subsets.

Work first over $`\mathbb F_p`$. Use the subset spaces $`V_j`$ above as
permutation modules, and write $`W_j`$ for the subspace of
coefficient sum zero.
The constants split off because $`\binom Nj`$ is a unit. We show
by induction on $`j`$ that $`W_j`$ has no nonzero trivial subquotient,
using $`W_0=0`$. The property passes to submodules and quotients
and is preserved under finite direct sums. For the last fact,
if $`U/V`$ is a nonzero trivial subquotient of $`A\oplus B`$, examine
the image of $`U\cap A`$ in it. If the image is nonzero, $`A`$
already has such a subquotient. Otherwise project to $`B`$ and use
$`U\cap A\subseteq V`$.

Suppose $`U/V`$ is a nonzero trivial subquotient of $`W_j`$. For any
$`j`$ disjoint transpositions $`\sigma_i`$, the product
$`\prod_i(1-\sigma_i)`$ takes $`U`$ into $`V`$. It acts as the outer
product $`T T^{\mathsf t}`$ of the corresponding vector of signed
choices. Indeed only subsets with one element of every pair give
nonzero columns. If any such operator is nonzero on $`U`$, then $`V`$
contains one vector of signed choices and all its translates, so
$`P_j\subseteq V`$. Now $`W_j/P_j`$ embeds by the $`D_l`$ into the sum
of the lower $`W_l`$, contradicting induction. Otherwise
$`U\subseteq P_j^\perp=\sum_l D_l^{\mathsf t} V_l`$.
Each transpose takes constants to constants and zero-sum vectors
to zero-sum vectors. Splitting off constants shows
$`U\subseteq\sum_l D_l^{\mathsf t}W_l`$, again impossible.
This proves the induction.

Let $`W=\bigoplus_{j=0}^J W_j`$. In the group algebra over the field,
some element of coefficient sum one kills $`W`$. Otherwise the
coefficient sum vanishes on the kernel of the action map to
$`\operatorname{End}(W)`$, so descends to a nonzero trivial quotient
of its image. This is impossible since under left multiplication
the space of endomorphisms is a direct sum of copies of $`W`$.

Lift this element to an integer linear combination $`K`$ of permutations,
adjusting its coefficient sum to one. On the direct sum of the
integer zero-sum lattices its action vanishes modulo $`p`$. Hence
the characteristic polynomial $`f`$ there has $`f(1)`$ prime to $`p`$.
By Cayley-Hamilton $`\kappa=f(K)/f(1)`$ has coefficient sum one and
annihilates all the zero-sum modules over the rationals. Thus all
point masses on $`j`$-subsets have the same image, necessarily uniform
since permutations preserve the uniform distribution.

## A graph carrying a correction

It remains to prove the lower bound through width $`k=r+t-1`$.
For $`h=0`$ a single inconsistent addition row invisible at width
$`r-1`$, with its labels pinned individually, suffices. Assume
$`h\ge1`$, and set

```math
B=(r+2)2k,\qquad J=k+B.
```

We construct a finite connected graph $`H`$ with ports, again of
degree $`r`$ including ports. Assign a direction to each ordinary
edge and consider field-valued flows with prescribed net outflow
at each vertex. All directions can be chosen freely, since reversing
one just changes the sign of its label. In each source core use
the directions away from the center.

Take $`M_0\ge2J`$, $`M_0\equiv-1\pmod{p^z}`$ for $`p^z>J`$, and
$`M_0`$ disjoint ordinary cores with the measure $`\beta`$ above.
Their ports form input positions for a system of paths. Also
provide one input from a single additional source vertex $`o`$.
Add other single source vertices, each with one input position,
to bring the number of inputs to $`N\ge2J`$ congruent to $`-1`$
modulo $`p^z`$. These single vertices each have $`r-1`$ spare external
ports.

Use $`J+1`$ successive layers, each connecting $`N`$ input positions
to $`N`$ outputs. At each input put a full binary splitting tree of
$`N`$ leaves, and at each output a reversed merging tree of $`N`$
leaves. Join the corresponding leaf edges so each input has one
connection to every output. More precisely each pair of an input
and output gives a single edge joining the parents of the respective
leaves, with one distinct leaf used at each tree for each such
edge. Only internal tree vertices are kept, all of degree three.
An output is connected by one edge to the next input of the same
index. At the first layer the input edges are precisely the ports
from the sources just specified. The last outputs give terminal
ports. Give every tree vertex $`r-3`$ spare external ports. Thus the
external ports of $`H`$ are the terminal ports and the spare ports.

A permutation in a layer gives $`N`$ vertex-disjoint paths, one
from each input to its permuted output using the appropriate
connection. The full sequence of permutations gives $`N`$ disjoint
paths from the first inputs to the terminal ports within the
network. Each input label is transmitted unchanged on its path,
with signs according to directions. Unused edges and spare ports
carry zero.

Every nonempty subset of vertices of $`H`$ has at least $`r`$ boundary
positions, counting external ports. If it meets a core, take the
core boundary for the vertices present in that core. Each internal
cut edge remains a boundary edge. For each port counted, follow
its path to the first exit from the subset, including a terminal
port if necessary. These exits are distinct, giving at least $`r`$
boundary positions associated to that core. The same holds at a
single source vertex, using its spare ports as well.

Otherwise the subset consists only of tree vertices. From any
one of them there are three edge-disjoint routes to the first
inputs or the terminal ports, ignoring spare ports. For a splitting
vertex go back to its input, and through its two branches to distinct
outputs. Extend through earlier or later layers using, for example,
the identity permutations. For a merging vertex reverse this
description. Thus there are at least three boundary positions
besides the $`r-3`$ spare ports at that vertex. Moreover for any
actual choice of permutations, every path meeting this subset
must enter and leave it, so its contribution to the boundary
uses at least two positions.

### A polynomial family

For an integer $`0\le T\le M_0`$ choose a uniform $`T`$-subset of the
ordinary cores to be active. At each active core independently
use $`\beta`$, and use the all-zero point at every other core. Give
the input from $`o`$ label one and all other single inputs zero.
Sample the permutation at each layer independently from $`\kappa`$.
This gives a signed measure of mass one on flows in $`H`$. Every
individual flow obeys net outflow one at $`o`$ and zero elsewhere
in $`H`$. There are exactly

```math
L=1+pT
```

occupied inputs, carrying one. For any nonzero desired deficit
$`g`$ in the field, scale all labels by $`g`$, retaining the same
occupied paths. For deficit zero use deterministic zero.

Each joint observation weight through $`J`$ positions is a rational
polynomial in $`T`$ of degree at most the number of observations.
Indeed fix the permutations. A tree observation reads at most
one source port, and otherwise gives a constant. At each ordinary
core expand the measure as

```math
\delta_0+z_i(\beta-\delta_0),
```

where $`z_i`$ is the indicator of activation and $`\delta_0`$ denotes
the zero labeling. For a product involving $`a`$ distinct $`z_i`$,
its mean is $`(T)_a/(M_0)_a`$. This proves the assertion. Evaluate
these observation weights at $`T=-1/p`$. They give compatible
rational tables, since polynomial identities through this degree
are determined by $`T=0,\ldots,M_0`$.

In every such table the observed terminal ports are jointly zero,
even in the presence of the other observations. More generally
whenever a layer has no observation inside its trees or on the
connections between them, all observations downstream of that
layer are zero in these tables. Count the entering edges as
upstream and the exiting edges as downstream. Indeed condition
on the choices before that layer and on all later permutations.
For a fixed set of $`j\le J`$ distinct outputs of the layer, the
weight that all are occupied equals

```math
\binom Lj/\binom Nj=(L)_j/(N)_j ,
```

since their preimage is uniform. The inverse permutation measure
has this same property by transposing the uniform action.
Inclusion-exclusion gives all downstream observation weights
as polynomials in $`T`$, independent of the upstream choices,
with degree at most the number of downstream observations. At
$`T=-1/p`$ these are exactly the deterministic zero observations.
Multiplying by the upstream observation polynomial still fits
the total degree bound, so the factorization persists at the
evaluation. Every set of at most $`J`$ positions leaves such an
empty layer ahead of the terminal ports.

### Valuation estimate

For fixed permutations, group the reads of an observation at
the ordinary cores, counting repeated reads once. Let $`j_i`$ be
the number of positions read in core $`i`$, and put

```math
E=\sum_i\min(j_i,d).
```

For any term of the above expansion using $`a`$ distinct $`z_i`$,
for a nonzero contribution each of the $`a`$ cores must have
$`j_i>0`$, since the difference
has zero mass. If $`m`$ of the $`a`$ have $`j_i\ge d`$ and $`b=a-m`$,
then $`dm+b\le E`$. The $`b`$ smaller projections of the difference
each supply a factor $`p`$. Since

```math
v_p((-1/p)_a)=-a,\qquad v_p((M_0)_a)=v_p(a!),
```

the evaluated term has valuation at least $`-m-v_p((m+b)!)`$.
The permutation coefficients are $`p`$-integral.

These estimates add across independent copies of $`H`$. With $`E`$,
$`m`$, $`b`$ now summed over copies, the same bound holds since the
multinomial coefficient is integral. In particular, if

```math
E\le d+t-1,                     \tag{2}
```

then every weight has valuation at least $`-h`$. For $`d<p`$ and
$`m\ge1`$ this follows directly from (1). When $`m=0`$ and $`b>0`$,
use $`v_p(b!)\le (b-1)/(p-1)`$ and $`d+t-1\le d(h+1)-1`$ to obtain
the same bound for $`d<p`$. For $`d=p`$ and $`m+b>0`$ use instead

```math
m+v_p((m+b)!)\le\frac{pm+b-1}{p-1}
        \le\frac{d+t-2}{p-1}<h+1.
```


## Building the inconsistent instance

Take a finite connected regular simple graph $`F`$ of degree the
number of external ports of $`H`$ and of sufficiently large girth.
Expand every vertex to a copy of $`H`$, identifying each base edge
with a connection between the corresponding external ports, one
edge at each port. Call the resulting graph $`G`$. The degree in
$`F`$ is at least $`r`$. Such base graphs exist by the following
construction. For a required degree $`D`$ and girth greater than $`A`$,
take one involutory letter for each of the $`D`$ neighbors. On the
finite reduced words of length at most $`A`$ let each letter interchange
all pairs related by adjoining that letter on the right and reducing
when both words are present, fixing the other words. Every nonempty
reduced word through length $`A`$ moves the empty word. Thus the
finite group generated by these permutations has no such relation.
Its graph of right multiplication by the generators is as required.

Take one field variable per edge of $`G`$, orient the edges and
prescribe net outflows at the vertices with nonzero total, making
the system inconsistent. For an edge set $`U`$ of size at most
$`2k`$, call a component of $`G\setminus U`$ small if it meets at
most $`B`$ copies of $`H`$, and large otherwise. Every large component
meets at least the girth of $`F`$ many copies. Indeed if a component
meets $`b`$ copies inducing a forest, at most $`2k`$ of them have
internal deletions. All the others are fully present. Hence

```math
r(b-2k)\le 2(b-1)+4k
```

by counting forest edges and deleted external edges, giving
$`b\le B`$. Take the girth above $`(2k+1)B`$. Thus every large
component retains a large piece after further deletions through
the budget $`2k`$, by counting pieces.

Let $`S(U)`$ consist of labels on $`U`$ completable on every small
component. These sets are nonempty affine spaces, are locally legal,
and restrict onto smaller ones. Indeed a small component can only
split into small pieces on deleting additional edges, giving
restriction. For extension, solve all previously small components.
In every large one solve all equations except possibly one placed
in a piece remaining large after deletion. This is possible along
a spanning tree, keeping that equation for the root. Already
specified edges, even those with both ends in the same component,
simply adjust the net outflows.

### Pinned tables

Fix any pin in $`S(P)`$ with $`|P|\le k`$. In each large component
of $`G\setminus P`$ choose a whole copy of $`H`$ at $`F`$-distance
more than $`3B+10`$ from all copies touched by $`P`$. This is possible
by also taking the girth greater than $`2k`$ times the maximum ball
size at radius $`3B+10`$ in the fixed degree of $`F`$. These chosen
copies are at mutual distance greater than $`3B+10`$, since a
shorter path from one would stay in untouched copies and join
the two components. Take a deterministic assignment extending
the pin and solving all equations except possibly at the vertices
$`o`$ of the chosen copies.

Use in each chosen copy the rational observation tables above
for its remaining deficit at $`o`$, independently across copies.
Give every other edge zero correction. This assigns a correction
on a shared external edge of a chosen copy according to that
copy, since no edge joins two chosen copies. Add the corrections
to the deterministic assignment. The resulting rational tables
are compatible through $`J`$ and agree deterministically with the pin.

For $`|U|\le k`$ these tables are supported on $`S(U)`$. To check
one small component $`C`$ of $`G\setminus U`$, temporarily include
also all undeleted external edges inside $`C`$ in the observations.
There are at most $`B-1`$ such edges since the copies met induce
a forest in $`F`$. The enlarged set still has size at most $`J`$.
Every now observed external correction is zero, including on
terminal ports, by the empty-layer argument. Every contributing
tuple on this enlarged set has an extension satisfying the
required equations inside all chosen copies. In fact for every
integer $`T`$ each sampled labeling there satisfies them, so any
observation lacking such an extension has identically zero
polynomial. Thus the equations on the vertices of $`C`$ lying
in chosen copies can be completed with the observed labels.
Use the deterministic assignment in all its other copies. These
completions agree across the external edges just observed, and
all exterior edges of $`C`$ belong to $`U`$. Consequently every
contributing tuple completes on $`C`$. Projection to $`U`$ and the
separate check for each $`C`$ prove the assertion.

### The discount on restricted contexts

Call $`U`$ restricted if $`G\setminus U`$ has a small component.
For any restricted $`U`$ of size at most $`k`$ we can take
$`E\le |U|-(r-d)`$ in the valuation estimate, giving (2).
Choose one such small component $`C`$.

If $`C`$ meets any unchosen copy, choose an unchosen leaf in the
tree of copies it meets, allowing a singleton. This is possible
since at most one chosen copy occurs. Apply the boundary bound
for $`H`$ to the vertices of $`C`$ in that leaf. At least $`r-1`$
positions are edges of $`U`$, excluding the possible connection
to the rest of the tree. Their corrections are deterministic zero
jointly with all other observations, since even a connection to
a chosen copy can only read a spare or terminal port. Omit these
observations before applying the valuation estimate.

Otherwise $`C`$ lies in one chosen copy. For each fixed choice of
permutations use its boundary positions from the proof of the
boundary bound for $`H`$, all of which belong to $`U`$. If a source
core is met, at least $`r`$ of the reads involve only that one
core or constants, and that core costs at most $`d`$. A single
source vertex met gives $`r`$ deterministic reads. In the remaining
case at least $`r-3`$ boundary positions are spare ports. Among
the other boundary positions there are at least three, and each
path supplying a read there is seen at least twice. Thus at least
two more observations are saved by counting distinct source
positions only. This proves the claimed discount in every case.

### Clearing denominators

Multiply by $`p^h`$, keeping the tables on the restricted contexts
and the pin and on all their subsets. They now have coefficients
in $`\mathbb Z_{(p)}`$. Complete all remaining contexts through
width $`k`$ in increasing order of size by inclusion-exclusion on
the facets, with zero as default label. Indeed on unrestricted
contexts the support is the whole product. Using the tensor
basis of $`\delta_0`$ and $`\delta_x-\delta_0`$ in each variable,
all coefficients except those with all factors differences are
specified consistently by the facets. Set the remaining ones to
zero. Clear the denominators to obtain an integer pinned witness
of mass $`c p^h`$ with $`p\nmid c`$.

A second pinned witness with integer weights has mass a pure
power of $`p`$. For each $`|U|\le k`$ take the uniform law on the
fiber of $`S(U\cup P)`$ at the prescribed pin and project to $`U`$.
These fibers exist because the supports were defined through
$`2k`$. Surjective affine maps have equal fiber sizes, so the laws
are compatible. Their denominators are powers of $`p`$ and can be
cleared simultaneously. By multiplying this second witness we
may take its mass to be $`p^l`$ for some $`l\ge h`$. An integer
linear combination of the two witnesses therefore has mass
exactly $`p^h`$ by Bézout. This works separately for every pin.
Send one to any $`b\in M`$ with $`p^h b=u`$.

### Encoding by addition

For each incoming edge in a prescribed net outflow equation,
use an alias for its negative by requiring the two labels to sum
to zero. With these signed labels the equation reads
$`x_1+\cdots+x_r=b`$. Require $`x_1+\cdots+x_{r-1}=z`$ and
$`z+x_r=b`$ with fresh $`z`$. Encode sums of two by padding with
fresh zeros and pin all constant labels by singletons. Read
$`z=b-x_r`$, each negative alias as indicated, and constants by
their fixed values. Thus every variable reads at most one
original edge. Every visible first equation reads a whole star,
and the other equations hold under the readings. Images of the
support family restrict surjectively, every new pin lifts to a
pin on at most as many edges, and the pushed tables witness it.
Any actual solution would give a solution of the impossible
flow system. This proves the lower bound and the theorem.

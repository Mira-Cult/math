# Decision with a specified mass

For a finite singleton-expanded template $`T`$ of size $`n`$, put $`r`$ equal
to an arity bound, $`r\ge1`$. In the [stable family test](fixed-point.md#stable-families)
use an arbitrary abelian group $`M`$ of table entries and a distinguished
$`u\in M`$. At each pin $`s`$ on $`P`$ require $`\lambda_P=u\delta_s`$.
Every table in this witness then sums to $`u`$. The ordinary restriction
and nonemptiness requirements remain unchanged, including for $`u=0`$.
For infinite groups the question concerns existence of the witnesses.
We require no algorithm for an abstract group.

Let

```math
h_p=\sup\{j\ge0:u\in p^jM\}.
```

This definition concerns divisibility of one element. It does not
require a compatible sequence of choices of roots.

**Theorem.** A bounded width suffices precisely when $`T`$ is Taylor
and $`h_p<\infty`$ for every prime $`p`$ in the
[WNU spectrum](coefficient-rings.md#the-prime-test) $`\Pi(T)`$.
Writing $`H=\max(\{0\}\cup\{h_p:p\in\Pi(T)\})`$ in the positive case,
one may use

```math
(1+H)k_0,
```

where $`k_0`$ is the [prime-field bound](taylor-bound.md) $`k_L`$
(or $`r`$ in its direct cases). For $`H\ge2`$
a lower bound on the least sufficient width is
$`\lfloor H/2\rfloor+1`$. Thus for fixed $`T`$ the dependence on
$`1+H`$ is linear up to constant factors.

For a unital coefficient ring take $`u=1`$. Here $`h_p`$ is infinite if
$`p`$ is a unit, zero otherwise, since $`p`$ is central. Thus the precise
criterion on a Taylor template is that **none of its spectrum primes
be units**, with upper bound $`k_0`$. The integer case allows the
sharper $`k_I`$ in the Taylor theorem.
One can also test several groups separately on a common family by
using their product, whose distinguished element has the minimum of
the respective heights at each prime.

## A loss of at most a factor of one plus the height

Fix a prime $`p`$ with $`h=h_p<\infty`$. Take a stable family $`S`$ at
width $`(h+1)k`$. We claim its truncation to width $`k`$ has the usual
mass-one $`\mathbb F_p`$ witnesses. This needs no template assumption.

Fix a pin $`s\in S(P)`$ with $`|P|\le k`$. On the full product of the
variable domains consider the vector space of $`\mathbb F_p`$-functions
spanned by functions on scopes of size at most $`k`$. Factor by the
span of all such functions that vanish on the respective $`S(C)`$.
A functional on the quotient gives compatible tables supported on $`S`$
by testing point indicators. To obtain the desired pin it suffices
that evaluation at $`s`$ on functions of $`P`$ alone descends to their
image in this quotient, since then it extends by a basis.

Otherwise some function $`f`$ on $`P`$ with $`f(s)=1`$ is a sum of functions
$`F_i`$ on scopes $`C_i`$ of size at most $`k`$, each zero on $`S(C_i)`$.
Lift the functions to integers, retaining the stated value at $`s`$ and
all those zeros. Then pointwise on the full product,

```math
(f-\sum_i F_i)^{h+1}=0\pmod{p^{h+1}}.
```

Pair the expanded left side with the $`M`$-witness at $`s`$, reducing
entries modulo $`p^{h+1}M`$. Each product uses at most $`(h+1)k`$ variables.
Such pairing depends only on the sum as a function. Indeed use in
each coordinate the integral basis consisting of one and the indicators
of nondefault values. On every scope their products give a basis over
$`\mathbb Z/p^{h+1}\mathbb Z`$, and the pairing on each product is
specified by compatibility on its own variables. Each term with a
factor $`F_i`$ pairs to zero by restriction of the common supports.
The remaining $`f^{h+1}`$ pairs to $`u`$ modulo $`p^{h+1}M`$, nonzero by
the height hypothesis. This contradiction proves the claim.

Apply this argument at $`k=k_0`$ separately for every required prime.
The truncations have identical supports, so the Taylor theorem gives
a solution. A solution always supplies a family by point masses
multiplied by $`u`$.

## A prime with large height

For a Taylor $`T`$, fix $`p\in\Pi(T)`$ and $`k\ge1`$. Use the
[complete bipartite obstruction](taylor-bound.md#necessity-of-each-prime)
with $`w=3k+3`$. At the stage of field variables and private running
sums, the conditional uniform witnesses are rational. Each final
variable reads at most three field variables. In a triple defining
$`x+y=z`$, the first two values determine the third. Hence every tuple on at most $`k`$ final variables reads
an image of an affine projection onto at most $`2k`$ field variables.
This remains true on the stars extending the chosen lift of any pin.
Use the full reading scopes for compatibility as in that proof.
The uniform measure on these stars projects to a uniform measure on
that affine projection, so each final table entry has denominator
dividing $`p^{2k}`$.

If $`h_p\ge 2k`$, choose $`m\in M`$ with $`p^{2k}m=u`$. Multiply each of the
resulting rational tables by $`p^{2k}`$ and send an integer $`a`$ to $`am`$.
This gives the required $`M`$-tables on the common family at width $`k`$
despite unsatisfiability. It proves necessity and the stated finite
height lower bound.

## Templates with no Taylor polymorphism

We give an elementary obstruction with $`O_T(k^3)`$ variables and facts.
A separate application of the graph coloring lower bound of
[CGP26, Theorem 6.1](../references.md#sources) improves this size to
$`O_T(k)`$. The two-prime idea is related to
[LP26, Theorem 5.9](../references.md#sources) and the
[one-mark construction](converse.md#a-ternary-language).

### A common family with an unmatched row

Take $`w=3k+4`$. Use $`2w+2`$ rows, half of type $`q=2`$ and half of
type $`q=3`$, and $`2w+1`$ columns. At position $`(i,j)`$ put a Boolean
variable $`x_{ij}`$. Forbid two ones in the same row or the same column
by pair constraints. At each row separately use a complete graph on the
column positions and one sink, orient its edges once and put a value
in $`\mathbb F_q`$ on each edge. Require outgoing minus incoming sum
$`x_{ij}`$ at a column vertex and $`-1`$ at the sink. Summing these
equations forces one mark in each row, more than there are columns.

Read one vertex at a time, observing all incident edge values and the
mark there if present. On at most $`w`$ vertices across the graphs take
all such readings satisfying their divergence equations, agreeing on
shared edges and with no conflicting marks. A set of these readings can
be completed on every touched row with one mark per row in distinct
columns. Keep the already marked columns. In each other touched row
choose an unobserved column avoiding those chosen in the other rows.
At most $`w`$ columns are observed in a row and at most $`w-1`$ have
already been chosen. After these choices the remaining divergence
requirements on the unobserved vertices in each row sum to zero,
so solve them on the remaining complete graph by a star to one root.
This proves extension between the stated contexts by doing the same
on the set of rows touched in the larger context.

For any fixed pin on at most $`w`$ vertices, choose an entirely untouched
row of type $`q`$. Match **all** other rows bijectively to columns,
using the preceding construction on touched rows first and assigning
the leftover columns arbitrarily to the other matched rows. Fix full
edge solutions on these matched rows extending the pin.

In the unmatched row set all observed marks to zero. Use the uniform
distribution on the incident edge readings satisfying the observed
equations and agreeing at shared edges. These are nonempty affine
spaces with surjective restrictions through width $`w`$, since a new
vertex can adjust its divergence on an edge to a fresh vertex.
Together with the fixed rows this gives compatible tables on the
common family pinned as desired, with denominators powers of $`q`$.
There is an untouched row of either type, so clearing denominators
and combining the two systems by Bézout gives **integer** mass-one
witnesses for every pin. Their supports may differ inside the same
family.

### Transfer to $`T`$

Use private running sums for each divergence equation, with typed
unary pins, ternary addition or subtraction, and a final test of the
column bit or sink value. The resulting relations have arity at most
three and a fixed finite alphabet. Each new variable is a function of
one vertex reading, assigning shared edges to one endpoint, so pushing
the family forward is valid. Every visible constraint reads agreeing
values since one may extend to the corresponding vertex first.
This costs at most one extra observation, so we may use width $`w-1`$.
There are $`O(w^3)`$ variables and facts, including the pair exclusions.

Use the [projection algebra and direct-power construction](converse.md#preserving-a-unary-observation)
on $`B\subseteq T`$ with quotient $`\{0,1\}`$. For clarity one can encode
the fixed alphabet by a fixed number of bits, each represented by
three further bits whose xor is its value. Use the inverse images
of legal codes and of all relations, allowing every choice of these
triples with the required xor. In any nonempty encoded relation the
output columns are distinct. Within a triple any two bits can be set
independently, and distinct triples have independent choices for any
one bit. Consequently the direct-power definitions do not identify
output variables, even when a logical equality is imposed. Use one
fixed representative code and lifts in $`B`$ for each letter, and fresh
internal witnesses chosen as functions of the legal data of each
occurrence. All relations and definitions have fixed size.

A solution would decode to a solution. For each new context take
the image of the previous family on the union of its reading scopes,
and for a pin push the witnesses of any preimage. Each variable reads
at most three old variables. The unions are nested, giving surjective
restriction and compatible tables. To verify a visible primitive fact,
extend first to all the old arguments of its defining occurrence,
which together with the union need at most $`3k+3`$ old variables.
This fits $`w-1`$. Finally send every integer entry $`a`$ to $`au`$. This proves the
failure for every $`(M,u)`$ on the same instances.

For the linear size variant instead start with a graph of large fixed
regular degree, chromatic number greater than three, accepted at
integer width $`3k+3`$. CGP26, Theorem 6.1 gives such graphs on $`O(k)`$
vertices with $`O(k)`$ edges. Fix a sufficiently large even degree so
the chromatic lower bound exceeds three, then a sufficiently large
constant ratio of vertices to $`k`$ for its width guarantee. Apply the
same code transfer directly to the three-color instance. This proves
the stronger size assertion subject to that theorem. $`\square`$

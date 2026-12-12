# Arbitrary coset rows in the presence of all binary cosets

Let $`\mathcal G`$ be a nonempty finite family of finite groups.
Variables may use different members of this family. Include all
unary and binary subgroup cosets, including those between different
sorts. Allow **any additional collection** of cosets in products
of these groups. Each row has finite arity and positions may repeat
variables. Use the [saturated affine test](nilpotent.md#from-tables-to-a-functional)
with a specified nonzero mass $`u`$ in an abelian coefficient group $`M`$.
Write $`\lambda`$ for the least sufficient positive level, or infinity.

For the full coset language on a single group at arity bound at
least three, [Gkantzounis, Theorems 3.7–3.9](../references.md#gk)
gives the nilpotence criterion over the integers and the corresponding
finite coefficient criterion. We allow the higher arity rows to be
chosen individually. Only two kinds of ternary rows need be tested. We also give a
[variant requiring just prime-order comparisons](pp-sections.md).

## The two tests

Work with sections of members of $`\mathcal G`$, meaning quotients of
subgroups. For any allowed row $`H b`$ take its subgroup $`H`$. Intersect
it with a product of subgroups of the input groups. From the result
read a tuple of outputs, each by a homomorphism on the projection
to **one** input position, with values in a section. A position may
be used many times or never. Denote by $`\mathcal C`$ all cosets of
all resulting subgroups. This includes every unary and binary coset
on sections, by taking preimages. The operation is closed under
iteration. Indeed restrictions pull back to individual restrictions
on the input positions, and readings compose.

Let $`J`$ consist of the primes $`p`$ for which $`\mathcal C`$ contains

```math
\{(x,y,x+y):x,y\in\mathbb F_p\}.
```

For $`p\in J`$ start $`B_p`$ with $`p`$. Add a prime $`q\ne p`$ to $`B_p`$
if $`\mathcal C`$ contains

```math
\{((x,b),(y,b),(x+y,b)):x,y\in W,\ b\in C_q\}
                       \quad\text{on }(W\rtimes C_q)^3,          \tag{1}
```

where $`W`$ is a simple $`\mathbb F_p[C_q]`$-module with nontrivial
action. Here $`C_q`$ is cyclic of order $`q`$. This second test implies
the first by restricting to a line in $`W`$ and $`b=0`$.

These are single-row tests. For a finite list it is enough even to
try restrictions generated, at every input position, by the entries
of at most three chosen tuples of $`H`$. Indeed the addition subgroup
has two generators. In (1) two nonzero vectors, one on each input
axis with the corresponding output, together with a simultaneous
generator of $`C_q`$, generate the subgroup by simplicity. Lift these
generators to the restricted row in a successful test. Restricting
further to the subgroups generated at each input by their entries
retains the generators and gives exactly the same image.

**Theorem.** The level $`\lambda`$ is finite precisely when

1. for every $`p\in J`$, some $`e\ge1`$ satisfies $`u\notin p^e M`$,
2. the sets $`B_p`$ are pairwise disjoint.

For a nonzero unital ring with $`u=1`$, the first condition says exactly
that each $`p\in J`$ is a nonunit. The saturated statement permits
unbounded row arity. For any bounded arity collection the same
criterion holds for a single system of compatible mass-$`u`$ tables
on locally legal assignments on variables alone.

Put $`b=\max_{G\in\mathcal G}\lfloor\log_2|G|\rfloor`$.
For $`p\in J`$ use the sublanguage $`\mathcal C_p`$ of $`\mathcal C`$
on the sections whose orders involve only primes in $`B_p`$.
Under the two conditions put

```math
\mu=\max\big(\{1\}\cup\{\lambda(\mathcal C_p):p\in J\}\big).
```

Then $`\mu`$ is finite and

```math
\mu\le\lambda\le\mu+3b.
```

One can replace $`3b`$ by $`b`$ if all groups in $`\mathcal G`$ are
$`B_p`$-separable for every $`p\in J`$, in particular if solvable.
If either condition fails, some fixed finite sublanguage admits
unsatisfiable instances on $`n`$ variables with $`O(n)`$ rows and
bounded occurrences per variable passing level $`\lfloor c n\rfloor`$
for a constant $`c>0`$ and unbounded $`n`$.

## Passing to sections and readings

The saturated level on $`\mathcal C`$ equals the original level.
First one may use sections as variable domains, requiring subgroup
membership and pulling binary comparisons back to representatives,
as in the [section argument](binary-hall.md#sections-and-necessary-conditions).
For a new row take a fresh copy of the original row on private
variables. Translate its labels to the subgroup, impose the individual
restrictions and compare with the required output labels. Translations
and homomorphism graphs on subgroups are binary cosets, also after
translation on the outputs. Use these comparisons separately for
each output. A solution of the new constraints projects to a solution
of the desired row.

For the table implication choose any fixed lift of each variable
label and any witnessing completion of each legal row tuple.
Each private variable, its unary rows, the copied row and all
comparison tuples read at the source row vertex alone, using the
chosen lifts of the argument labels there. A variable membership
row reads at its variable. Thus one source slot supplies each new
slot. Every arrow law holds by composition with the old readings,
including at repeated positions. Duplication holds because the
readings are fixed. This proves the equality and the lower bound
$`\mu\le\lambda`$. It is the direct table version of preservation
under definitions by conjunction and existential quantification,
consistent with the [fixed-template criterion](../references.md#bhz).

At arity at most $`r`$, width $`rL`$ on original variables gives
level $`L`$ by reading all indicated scopes. Conversely level
$`k+r-1`$ gives locally legal tables on $`k`$ variables. Indeed to
check a row with $`a`$ positions using $`j\ge1`$ distinct variables
in such a context, read the $`a`$ positions by duplication of the
row and its arrows, keeping the other variables. This takes at most
$`k+a-j`$ slots. Repeated variable labels agree by duplication.
Nullary rows are immediate.

## Lower bounds

We give the details for sparse instances. This uses the two-prime
construction of [Gkantzounis, Appendix O](../references.md#gk)
in a form allowing separate modules for the two charges.

On $`N`$ vertices take the directed multigraph of $`30`$ permutations,
with one edge from each vertex to its image under each permutation.
Choose the permutations so that for any disjoint sets $`A,B`$ each
of size at least $`N/5`$, there is an edge from $`A`$ to $`B`$.
Independent uniform permutations work with positive probability,
since the failure probability is at most
$`3^N(4/5)^{30N/5}<1`$. After removing at most $`N/20`$ edges there
is a unique connected component of size above $`N/2`$, ignoring
orientation. Otherwise take a union of components of size between
$`N/4`$ and $`3N/4`$, adding components until the lower threshold
is reached. Removing the tails of deleted edges from this union
contradicts the choice of permutations with the original complement
as $`B`$.

Give edges vector labels over $`\mathbb F_l`$ for a prime $`l`$ and
prescribe the sum of outgoing minus incoming labels at each vertex,
zero except at a vertex in the original large component. For every
set $`X`$ of at most $`N/20`$ edges take the marginal on $`X`$ of the
uniform solution of these equations with one correction. Subtract
the total charge at any vertex of the large component after
deleting $`X`$. Solutions exist by routing on a path, and form
a translate of a vector space, so the weights lie in
$`\mathbb Z[1/l]`$. The marginal is independent of the correction
vertex by routing the difference outside $`X`$. Thus these tables
are compatible under inclusion since the large components nest.
Every fully observed vertex has its correct charge, as it is
isolated after deletion.

Use partial sums at a vertex, starting at zero and imposing the
charge at the end, by ternary addition. For subtraction put the
updated sum on the input side. Each variable or row reads at most
$`60`$ edges. In the ordinary test for $`p\in J`$ a single nonzero
charge is impossible globally. Yet the preceding marginals supply
saturated tables through $`\lfloor N/2400\rfloor`$ slots by joint
reading. Clear denominators to obtain mass $`p^a`$. If condition 1
fails we can map the resulting integer tables to mass $`u`$ in $`M`$.

For (1) write $`\alpha`$ for the action of a generator. Use the
same graph on $`W`$ with quotient labels in $`C_q`$ while accumulating
by (1). Use zero charges except at the chosen vertex, where require

```math
(\alpha^c-\alpha^t)v
```

as final sum for its quotient value $`t`$, with $`0\ne v\in W`$.
This is a unary coset, by translating the subgroup $`C_q`$ on the
left by $`(\alpha^c v,0)`$ and on the right by $`(-v,0)`$.
Zero labels with unrestricted quotient are a subgroup. Summing
the equations forces $`t=c`$, since $`\alpha`$ has no nonzero fixed
vector and $`q`$ is prime.

If $`q\in B_p\cap B_{p'}`$ differs from both $`p,p'`$, take these
graphs for the two actions with $`c=0,1`$ and couple their final
quotients by equality. If $`q=p'`$, couple the first graph, with
$`c=0`$, to ordinary addition at $`q`$, with exceptional final charge
$`1-t`$ imposed by a binary coset on the two final labels. Interchange
the primes if needed. Each system is impossible. But at each of
$`t=0,1`$, use that value throughout the quotient labels. One graph
has zero charges, where zero vectors suffice. The other has the
local tables above. A row or variable now reads at most $`120`$ edges.
At level $`\lfloor N/2400\rfloor`$ this gives tables with denominators
powers of one prime at each choice, the two primes distinct.
Clearing denominators and using Bézout gives integer mass one.
Map one to $`u`$.

All constructions have $`O(N)`$ variables and rows with bounded
occurrences. The fixed replacements by the original language
preserve these estimates and the level, proving the lower bounds.

## Joint determination in one row

Consider any subgroup row of $`\mathcal C`$. Suppose a position
projects onto a group $`K`$ with unique nontrivial minimal normal
subgroup $`N`$. Suppose its label is determined by the other labels
together, but by no one of them alone. Then $`N`$ is elementary
abelian of characteristic $`p\in J`$, and every prime dividing
$`|K:C_K(N)|`$ lies in $`B_p`$.

Indeed take a minimal list of other positions giving this
determination. The projection to them and the distinguished
position is the graph of a surjective homomorphism $`f:U\to K`$
on a subgroup of the product of the listed groups. There are at
least two inputs. For an input $`j`$ let $`L_j`$ be the subgroup
of $`U`$ supported there alone. The image $`f(L_j)`$ is normal and
nontrivial by minimality, hence contains $`N`$. Distinct such
images commute. Thus $`N`$ is abelian, and elementary abelian by
minimality. Retaining two inputs supported at their positions
and restricting their images and the output to the same line
in $`N`$ gives ternary addition by three readings. Therefore
$`p\in J`$.

For a prime $`q\ne p`$ in the action choose a $`q`$-element $`y\in U`$
such that $`g=f(y)`$ acts with order $`q`$, by lifting a Sylow
subgroup and taking a power. Pick a nontrivial simple constituent
$`W\le N`$ for this action, possible by averaging, and write
$`\alpha`$ for the induced action. At each of two inputs $`j`$
put $`P_j=\{x\in L_j:f(x)\in W\}`$, regarded at position $`j`$.
Restrict that position to $`P_j\langle y_j\rangle`$, and every
other input to $`\langle y_i\rangle`$. Restrict the output to
$`W\langle g\rangle`$.

Read the two inputs as

```math
x y_j^s\longmapsto (f(x),s\bmod q)
                          \quad (x\in P_j).
```

This is a well-defined homomorphism onto $`W\rtimes C_q`$.
Indeed $`y_j`$ normalizes $`P_j`$ and induces $`\alpha`$ on its image.
If $`y_j^s\in P_j`$ then it maps trivially into $`W`$ by coprimality
and acts trivially on $`W`$ by commutativity, so $`q`$ divides $`s`$.
Use the analogous reading on $`W\langle g\rangle`$ at the output.

The tuple image is exactly (1). For any retained input tuple
remove its two $`P_j`$ factors by left multiplication in $`U`$.
The remainder belongs to $`U\cap\prod_i\langle y_i\rangle`$,
a $`q`$-group containing $`y`$. Its image in $`W\langle g\rangle`$
lies in $`\langle g\rangle`$, since the intersection of the image
with $`W\langle g\rangle`$ is a $`q`$-subgroup containing $`\langle g\rangle`$.
Conjugating the two $`P_j`$ groups shows that both exponents read
modulo $`q`$ equal the exponent read on this image. Restoring the
two factors adds their $`W`$ images. Conversely both factors and
the common powers of $`y`$ are available. This proves the assertion.

In particular, if $`K,N`$ fail this conclusion, in any row with
full projection at $`K`$ either one other position determines its
label, or the subgroup contains $`N`$ supported at this position
alone. Indeed failure of joint determination gives a nontrivial
normal subgroup supported there. This alternative also applies
to cosets by translation.

## Finiteness on one set of primes

For $`q\notin J`$ every Sylow $`q`$-subgroup of every variable
section is cyclic. Otherwise its quotient $`\mathbb F_q^2`$ gives
the three readings $`x,y,x+y`$ on a single input, by the
[section calculation](binary-hall.md#sections-and-necessary-conditions).

Moreover every Sylow $`q`$-subgroup $`P`$ of a row subgroup in
$`\mathcal C`$ is determined by its unary and binary projections.
This $`P`$ itself belongs to $`\mathcal C`$, by intersecting the
row subgroup with the product of the projections of $`P`$.
Suppose the assertion fails and take a smallest set of positions
where it fails on projection, at least three positions. At one
position $`i`$ factor its cyclic projection by the subgroup
supported at $`i`$ alone in this smaller row. The quotient is
nontrivial and its value is determined by the remaining labels.
It cannot be determined by a single other label. Indeed a tuple
satisfying all pair projections could then first be matched off
$`i`$ by minimality. The one pair would fix the quotient value,
and the subgroup at $`i`$ would give the desired label, a
contradiction. But the cyclic quotient has a unique nontrivial
minimal normal subgroup, of order $`q`$, so joint determination
would give $`q\in J`$.

Under the disjointness hypothesis, every sort and row of
$`\mathcal C_p`$ thus satisfies the requirements in the
[prime-field moment assertion](binary-prime.md#rows-and-moments)
at every prime $`q\ne p`$. We detail why this gives a **uniform**
sufficient saturated level over $`\mathbb F_p`$ even at unbounded
arity. Let $`t\ge1`$ be the degree required there for output degree
one, using the maximum order of a group in $`\mathcal G`$.
At level $`t+1`$ take the functional on sums of functions on up to
$`t`$ variables by the variable tables. We verify the single-row
vanishing condition (1) of that assertion.

First regard a row as one letter, retaining only tuples agreeing
on repeated positions. Indeed in any nonzero entry through $`t`$
slots containing that row, the remaining slot at an argument
has a point table of the entry's weight at each of its labels
by duplication and the arrows. These labels agree. Identifying
the repetitions gives a nonempty coset and preserves the Sylow
condition by the [closure facts](binary-prime.md#closure-facts),
using the pair diagonals and projection.

For a sum of functions of cost at most $`t`$ that vanishes on
assignments satisfying this row, replace all arguments from the
row in each summand by readings of that one letter. Every pairing
is unchanged by duplication and the arrows. The sum is now zero
as a function of the letter and the variables outside the row.
These compatible tables give a well-defined pairing on sums of
such functions by the tensor basis of constants and nondefault
indicators. Hence the original pairing is zero. This proves the
claim and thus the field bound.

Given $`e`$ as in condition 1, level $`e(t+1)`$ suffices for mass $`u`$
on $`\mathcal C_p`$. Use the
[coefficient reduction](binary-finite.md#necessity-and-the-families-on-one-set-of-primes)
directly on lists. In detail, pass to $`M/p^e M`$ and a cyclic
summand of the finite subgroup generated by all entries where
the mass is nonzero. Over $`\mathbb Z/p^j`$ level $`j(t+1)`$ suffices
by induction. If some entry through level $`(j-1)(t+1)`$ is
nonzero modulo $`p`$, fix it, reduce modulo $`p`$ and rescale, leaving
level $`t+1`$. All list laws act on the remaining slots and persist.
Otherwise the shorter lists take values in the subgroup of
multiples of $`p`$ and induction applies. At $`j=1`$ the mass suffices.
This proves finiteness of $`\mu`$.

## The mixed-prime argument

We give the precise changes to the [binary proof](binary-finite.md).
Use its notation $`B=B_p`$, $`B'`$ the complement, and $`D`$ the
residual for $`B`$-separability. Allow all base and lifted rows in
$`\mathcal C`$, on arbitrary sections of the given family. The
[incidence calculation](binary-finite.md#an-incidence-calculation)
already works for arbitrary rows.

The [two assertions for homogeneous bases](binary-finite.md#two-facts-about-homogeneous-base-instances)
continue to hold. Indeed every row used there stays in
$`\mathcal C`$ by individual restrictions and readings, including
splitting one input into two quotients and introducing graph
rows. The sole use of the two-input presentation was to give the
independent freedom of a minimal normal subgroup in the
[remaining action case](binary-finite.md#the-remaining-action-case).
For a unique minimal normal $`N`$ where $`N`$ and its action group
are not both supported on the same part of $`B,B'`$, joint
determination here gives exactly that freedom once no single
label determines the chosen one. Otherwise it would give
$`N`$ elementary abelian at some $`l\in J`$ with the action supported
on $`B_l`$, a contradiction by disjointness. This applies to the
projection onto the representatives of graph classes within
each row, still a row of $`\mathcal C`$. All graph and restriction
arguments there are on individual positions and use one further
slot, independently of arity.

Consequently the [lifting lemma](binary-finite.md#lifting-over-a-satisfiable-binary-instance)
holds at the same levels $`\mu+3m`$, or $`\mu+m`$ for $`B`$-separable
base groups of orders below $`2^{m+1}`$. In its separable case the
restricted rows after taking the Hall factors are in $`\mathcal C_p`$
by individual subgroup restrictions, so the present $`\mu`$ applies.
In its other case all simultaneous corrections still preserve each
lifted row. In fact a row read at one source slot displays all
its positions. For any simple quotient visible at several of
those positions their actions agree by the pair calculation, and
the single correction used for that target has a simultaneous
lift on the entire row, trivial off its visible positions.
The one further slot still suffices to check repeated positions.
No row needs to be read with its arguments in separate slots.

It remains to start the [final induction](binary-finite.md#completing-the-proof)
without the section reduction for binary rows. Call a group with
a unique nontrivial minimal normal $`N`$ admissible here if $`N`$
is elementary abelian at some $`p\in J`$ and the action group is
supported on $`B_p`$. Set $`c=1`$ under the separability assumption
and $`c=3`$ otherwise. For groups of order below $`2^{m+1}`$ we
prove sufficiency at $`\mu+cm`$. The case $`m=0`$ is immediate.
Call groups of order at least $`2^m`$ large.

Split every large group with distinct minimal normals into the
two proper quotients, imposing their joint image as a binary row.
The readings are jointly injective, the new groups are smaller
than $`2^m`$, and no level is lost. For the remaining large groups
which are not admissible, apply the graph step of the homogeneous
argument, now on cosets. We spell it out.

Take all pair projections involving such a group that are graphs
of affine isomorphisms on full groups. When one full label
is determined by one other, the projection is of this form.
Indeed the resulting surjective homomorphism after translation
has domain a subgroup of a group of order below $`2^{m+1}`$, and
target of order at least $`2^m`$, forcing a full isomorphism.
Thus the two groups are of the same type. After taking one
representative of each graph class within any row, each full
representative of the indicated type has independent freedom of
its $`N`$ by joint determination. In the original row this gives
the same freedom transported along the graph edges of that class.

Form graph components throughout the instance, including isolated
vertices. Transport root labels along a tree in each component.
The root labels satisfying all edges and all unary projections
of incident rows form a coset if nonempty, by intersecting
affine equalizers and inverse images of cosets. Every nonzero
entry through level $`\mu+cm-1`$ displaying any label in a
component obeys all its transports and unary restrictions, by
propagating the point in the one further slot along the arrows.
In particular the cosets are nonempty by nonzero mass.

For a proper root coset restrict all domains in the component to
its transports and identify them with their subgroups by right
translation. In a full component project every domain by its
unique minimal normal, including the images of the graph edges
as constraints. Take the corresponding restrictions and images
of the rows as well. The preceding support property justifies
all readings at level $`\mu+cm-1`$, also on row vertices since
they display all their labels. Thus the reduced rows are nonempty,
remain in $`\mathcal C`$ and inherit the list laws. A reduced
solution lifts by restoring the proper cosets and choosing any
root lift in each full component and transporting it. The graph
cycles are identities in a full component, and the independent
freedoms in every row guarantee legality.

All remaining large groups are now admissible. At each such
group take the indicated minimal normal, and use the trivial
kernel elsewhere. Project by these kernels. The groups are now
below $`2^m`$, so induction gives a base solution. Translate by
this solution and arbitrary lifts. For each $`p\in J`$ retain
just the kernels at that prime and apply the lifting lemma,
since their action groups are supported on $`B_p`$ and level
$`\mu+c(m-1)`$ remains. The base projections of these solutions
form cosets of subgroups of $`B_p`$-index by the incidence
calculation. They have a common point by coprimality of the
indices. Choose the respective lifts over it. Each original
row fibre splits into its primary cosets by powering, so this
choice solves every row as in the binary proof. With no retained
kernels simply use the base solution. This proves the induction
and the theorem. $`\square`$

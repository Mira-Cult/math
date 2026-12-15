# An explicit cohomological width for Taylor templates

**Theorem.** Let $`T`$ be as in [Taylor-template question](../README.md#question), of size
$`n\ge2`$ and maximum relation arity at most $`r\ge2`$. For each prime
$`p\le n`$ let

```math
L_p(n)=\max\{p^j:j\ge0,\ p^{j+1}\le n\},\qquad
 I_p(n)=
 \begin{cases}
  1 & n\lt p^3,\\
  p & p^3\le n\lt p^4,\\
  L_p(n) & p^4\le n .
 \end{cases}
```

For $`D=I,L`$ write

```math
k_D=\max\left(3,\ r-1+\max\bigl(\{1\}\cup
           \{D_p(n):p\in\Pi(T)\}\bigr)\right),
```

where $`\Pi(T)`$ is given by the [finite WNU test](coefficient-rings.md#the-prime-test).
Then the iterated integer test at width **$`k_I`$** accepts a finite
input exactly when it maps to $`T`$. Moreover, in the maximum
defining $`k_I`$, for every $`p\in\Pi(T)`$ with $`p^4\le n<p^5`$
one may replace $`r-1+I_p(n)`$ by

```math
\min\bigl(r-1+L_p(n),\lceil C(r+p)\rceil\bigr)
```

for an absolute $`C`$. More generally, if $`h=\lfloor\log_p n\rfloor\ge3`$,
one may also take the minimum with

```math
2r+20p^{h-2}+1 .
```

This [relative Magnus bound](relative-taylor.md) is explicit and
saves a factor of order $`p`$ in the prime-dependent term compared
with $`L_p(n)=p^{h-1}`$. The [four-factor refinement](sylow-layers.md#four-factors)
is asymptotic. In particular if every required prime satisfies
$`n<p^5`$, integer width $`O(r+n^{1/3})`$ suffices.

For a common surviving family
with a separate prime-field witness for each pin at each required
prime, **$`k_L`$** suffices. Each prime of $`\Pi(T)`$ is necessary in
this variant even allowing arbitrary bounded width. When $`n\le1`$
or $`r=1`$ use $`r`$ by direct inspection.

One may always replace $`\Pi(T)`$ by all primes at most $`n`$. With
that replacement **$`k_L`$ is the exact worst-case prime-field width
for every $`n\ge2`$ and $`r\ge3`$**. This holds whether one tests all
these primes or just the required ones on each template. Over the
integers the bound is $`\max(r,3)`$ for $`2\le n<8`$. The optimal general
integer bound is open.

This addresses the quantitative question in
[PW26, §6](../references.md#pw26). The common prime-field test
for all $`p\le n`$ is that of [PW-R, Theorem 1.1](../references.md#pw-r).
We adapt the structural induction of [Zhuk](../references.md#zhuk24)
and PW26, §5, using a [connected weakening](connected.md) that may
be unlinked. We preserve width through this step by
[gluing on a common block](gluing.md) and restricting by terms.
The remaining step is a central lifting problem with a prescribed
tuple. We use [permutation groups](central.md) over prime fields and
[a further central series argument](sylow-layers.md) over the integers.

## Setup and operations on families

By the [fixed-point argument](fixed-point.md), it suffices to handle
instances preserved by a common idempotent weak near-unanimity (WNU)
operation of arity at least three. This means that putting a single
exceptional argument among equal arguments gives the same result at each
position. Allow different finite domains $`D_x`$ at different variables,
each with an operation of the same arity, and rows $`R_C`$ on scopes $`C`$
preserved coordinatewise. This includes unary singleton constraints.
Repeated variables have been identified, and nullary constraints checked.

We prove the result with variables partitioned into blocks. Each row
meets at most $`r`$ blocks and may use any number of variables in them.
Contexts are all subsets of variables meeting at most $`k`$ blocks.
Initially each variable has its own block. This device serves only in
the proof.

Use [stable families](fixed-point.md#stable-families) on these contexts.
Fix the original size bound $`n`$ and arity $`\ell\ge3`$ of the common
WNU. In the formulas above replace $`\Pi(T)`$ by

```math
\{p\le n:p\text{ prime and }p\nmid\ell\}.
```

Work either with integer witnesses at $`k=k_I`$, allowing the refinements,
or witnesses over
every prime field in this list at $`k=k_L`$, with the same sets
$`S(U)`$ for all primes. An empty list in the field version requires
just ordinary consistency. The fixed-point proof works for this
variant by extending each witness by zero separately. A solution
gives stability at every width using point masses.

Here are the operations we will use.

* A greatest stable family exists whenever any does, by unions and zero
  extension. It is closed under every coordinatewise polymorphism.
  Indeed on each context apply the operation to tuples from the family.
  Images restrict surjectively, and each image pin has a witness obtained
  by pushing forward the product of the witnesses for preimage pins.
  The resulting family is stable, hence contained in the greatest one.
* We can truncate to a smaller width. We can tighten each domain to its
  unary support and each row to $`S(C)`$, preserving stability. This keeps
  all solutions for the greatest family. For a family closed under the
  operation, the tightened instance is still preserved.
* Coordinate maps can replace a variable by one or several coordinates in
  its block. For a new context take the old context of all touched variables
  and push forward its set and tables to the specified coordinates.
  Extensions lift by choosing an old preimage and extending it. For each
  new pin push the witnesses of a chosen old preimage. This works whenever
  all surviving tuples map to legal tuples on the new rows.

The following additional operation gives the [moment application](moments.md).
The original explicit decision bounds avoid this cost.
The four-factor and relative refinements budget for slicing
in their separate estimates.

* Fix $`s\in S(T)`$ on $`t`$ blocks. At width $`k-t`$ take on $`U`$ the restrictions
  of the tuples in $`S(U\cup T)`$ agreeing with $`s`$. This is nonempty and
  restricts onto the smaller sets by extension. For a new pin $`v`$ on $`V`$
  use the original witnesses pinned at $`v\cup s`$ on $`V\cup T`$. On $`U\cup T`$
  keep just the entries agreeing with $`s`$, then marginalize to $`U`$.
  The marginal equations hold since restrictions before the final
  projection retain all of $`T`$. This gives stability with the corresponding
  unary pins. If $`S`$ is closed under an idempotent operation, so is this
  sliced family.

## The induction parameter

Pass to a common **special** WNU operation $`w`$ of arity $`s\ge3`$.
For $`f_a(b)=w(b,a,\ldots,a)`$ this means $`f_a^2=f_a`$. Indeed use the
balanced composition tree of depth $`n!`$ of the original operation. Each
new one-exception map is the $`n!`$-th iterate of an old map, idempotent
on a set of size at most $`n`$. This new arity is a power of $`\ell`$,
so has exactly the same prime divisors. Work with just this operation
in each sort.

A congruence is a compatible equivalence relation. Centrality
means the [term condition](central.md#central-translations)
$`C(1,\eta;0)`$ for $`w`$.

We prove by induction on the current maximum domain size that every
instance preserved by a special $`s`$-ary WNU with a stable family at
width $`k`$ has a solution. The original $`n,s,k`$ and coefficient list
remain fixed, and the number of variables in a block is unrestricted.
The assertion is immediate for singleton domains or no variables since
each row is visible. Suppose a counterexample exists at the current
size $`m\le n`$, with the assertion true for smaller sizes.

Choose a stable family $`S`$ closed under $`w`$ minimizing the sum of its
unary support sizes in this instance. This is possible by the greatest
family property. Tighten domains and rows to $`S`$. We retain an
unsatisfiable instance with all unary supports full and all rows
projecting onto their domains. In particular the maximum domain size
remains $`m`$, or induction would solve the instance.

For any variable $`x`$ and any proper compatible subset $`Y\subsetneq D_x`$,
there cannot exist, for arbitrarily large $`N`$, an $`N`$-ary term sending
**every surjective word** from $`D_x^N`$ into $`Y`$. Otherwise the
[common-term restriction](gluing.md#restriction-by-a-common-term)
would give a stable family with unary support at $`x`$ contained in $`Y`$.
Take its closure under $`w`$ by successively adjoining images under
$`w`$ and taking unions. Stability persists by the operations above,
and compatibility keeps the support at $`x`$ inside $`Y`$. This contradicts
minimality in the original instance.

## A missing value and its linkage component

A path alternates variables and incident rows, each step using the
corresponding binary projection. We allow repeated visits.
Cycle consistency holds at width $`k`$ without spending a pin. Each surviving
pair on a row extends to the whole row, as its scope meets at most $`r`$ blocks.
To traverse a closed path, start with the prescribed value and retain the
start variable and the current variable. Extend to the next variable in a
context of at most three blocks, and forget the preceding one. Thus every step
belongs to the corresponding row projection, with the given start value
recovered at the end.

Take the [connected weakening](connected.md#statement) $`J`$, missing a
value at $`z`$. Its rows are rectangular, without dummy positions, with
proper linear irreducible forks $`\delta_{x,c}`$, and are connected by adjacency
bridges. Every row has at least two arguments by subdirectness. Restrict
the family to the participating variables. Every surviving tuple on a
weakened scope extends to the parent row, hence is legal. Cycle
consistency passes to $`J`$ by using the parent rows along any path.

For each variable $`x`$ let $`\tau_x`$ relate the labels joined by a closed row
path at $`x`$. This is a congruence. Symmetry and transitivity use path reversal
and concatenation. For compatibility vary one argument along such a path,
keeping the others returning to themselves by cycle consistency, and apply $`w`$
along the path. Every incidence fork lies in $`\tau_x`$ since two labels
interchangeable in a tuple have a common neighbor at another position of the
row.

The graph of pairs $`(x,b)`$ with edges given by binary projections has each
component meeting every participating variable by subdirectness and
connectedness of the incidence graph. Its intersection with each $`D_x`$
is one $`\tau_x`$-class, a subalgebra. If all $`\tau_x`$ are equality then
each component gives a solution of $`J`$ through every one of its labels.
Indeed each label has support in every incident row, and the other
entries must be the unique labels in the same component. This contradicts
a missing value. Thus the number of components is strictly less than $`m`$.

## A quotient smaller at every incidence

For each incidence $`i=(x,c)`$ write $`\delta_i`$ for its fork. It is
[linear](connected.md#bridges), so $`\delta_i^*`$ is a congruence strictly
larger than $`\delta_i`$, contained in every strictly larger compatible
binary relation saturated under $`\delta_i`$. Set

```math
\gamma_i=
 \begin{cases}
   \delta_i^* & \delta_i<\tau_x,\\
   \delta_i   & \delta_i=\tau_x .
 \end{cases}
```

Thus $`\delta_i\le\gamma_i\le\tau_x`$. Replace $`x`$ by one coordinate per
incidence in its block, with domain $`D_x/\gamma_i`$. These domains
all have size strictly less than $`m`$. In the first case $`\gamma_i`$
is nonzero, and in the second the quotient size equals the number
of components.

Use one row at each variable $`x`$ consisting of the joint images of
$`D_x`$ in its incidence coordinates $`H_x`$, and one row at each $`c`$
consisting of its image on the corresponding incidences. The
instance is compatible and receives the projected stable family,
whose support on $`H_x`$ is the whole joint image. Write
$`\pi_x:D_x\to\prod_{i\in H_x}D_x/\gamma_i`$ for this map.

**Every $`b\in D_x`$ has a solution of this quotient instance taking
$`\pi_x(b)`$ on $`H_x`$.** To see this, let $`Y`$ be the projection of the
solution set to $`H_x`$, and $`Y'=\pi_x^{-1}Y`$. These are compatible.
For every sufficiently large $`N`$, some $`N`$-ary term takes all
surjective words on $`\pi_x(D_x)`$ into $`Y`$. Otherwise apply the
[subdirect relation alternative](gluing.md#the-alternative-of-a-subdirect-relation)
at $`H_x`$. The resulting row on copies of $`H_x`$ lies within one
block. Attaching copies of the quotient instance gives a compatible
instance still on domains of size less than $`m`$ with a stable family
at width $`k`$ and no solution, contradicting induction. These terms
take all surjective words on $`D_x`$ into $`Y'`$ by composition with
$`\pi_x`$, so minimality forces $`Y'=D_x`$.

Every quotient solution stays in a single component since
$`\gamma_i\le\tau_x`$ and the variable and row images match along
all incidences. Consequently a quotient solution just obtained for
$`b`$ uses only images of labels in its component, and each witnessing
tuple in a row of $`J`$ also lies in that component.

## Choosing the component

Let $`z`$ be a variable where the solution projection of $`J`$ omits a
value. There is a missing value $`a`$ in the **least ideal of its own
$`\tau_z`$-class**. Otherwise the projection would contain all these
least ideals. The
[simultaneous ideals lemma](gluing.md#simultaneous-least-ideals-in-congruence-classes)
applied to the relation generated by surjective words would supply
terms sending all such words into this proper compatible projection
for arbitrarily large $`N`$. Again this contradicts minimality.

Use the component of $`(z,a)`$ and let $`K_x`$ be its $`\tau_x`$-class
at $`x`$. We can restrict the family to the chosen component at no cost in width.
Indeed every surviving tuple on a nonempty context lies in a single
component. Retain any two specified endpoints and follow a path between
them by extending to triples, forgetting intermediate labels but
retaining the far endpoint. Each step lies in the binary projection
of its row. Keep the tuples in the chosen component on every nonempty
context. Ordinary extension holds, also from the empty context since
all unary supports were full. For each nonempty retained pin restrict
its signed tables to this component at nonempty contexts. Projections
commute with this restriction between nonempty contexts. Each singleton
table still has total mass one, by passing via pair contexts from a
variable of the pin. The empty table therefore still works.
For the empty pin use any one of these systems.

### Centrality within the component

Use the [bridge definitions](connected.md#bridges) and
the [within-row bridges](connected.md#within-row)
from the connected weakening argument. For any two rows at a given
variable, an adjacency chain gives a bridge between their two forks
there. Its trace contains the pairs realized by a closed path at this
variable, hence is reflexive by cycle consistency. Thus we may change
rows at **any** shared variable using a bridge with reflexive trace.

Fix an incidence $`(x,c)`$, abbreviating $`\delta=\delta_{x,c}`$.
Following any closed path at $`x`$, crossing rows by within-row bridges
and changing rows as just described, gives a self-bridge at $`\delta`$
whose trace contains all pairs realized by that path. Compose these
bridges, one path per pair of $`\tau_x`$. Every trace is reflexive so the
resulting self-bridge $`T`$ has trace containing $`\tau_x`$. Put
$`\nu=\mathrm{pr}_{1,2}T`$. This is a compatible $`\delta`$-saturated
relation strictly larger than $`\delta`$.

For a term matrix with parameters from $`K_x`$ and the two column tuples
related entrywise by $`\nu\cap K_x^2`$, the two output rows have a common
right pair in $`T`$. Use for each column generator a witness in $`T`$.
For a row generator taking values $`u,v\in K_x`$, attach the *same*
diagonal pair to $`(u,u)`$ and $`(v,v)`$, possible since the trace includes
$`K_x^2`$. Apply the term in $`T`$. Thus $`\delta`$-equivalence across one row
implies it across the other, the condition $`C(1,\nu;\delta)`$ on $`K_x`$.

Since $`\gamma_i\subseteq\nu`$ by irreducibility, and $`\gamma_i`$
is a congruence, this gives the central congruence

```math
\eta_i=(\gamma_i|_{K_x})/(\delta_i|_{K_x})
     \quad\text{on}\quad B_i=K_x/(\delta_i|_{K_x}).
```

Here $`i=(x,c)`$. On each nonsingleton $`\eta_i`$-class the operation
$`w`$ is the $`s`$-ary sum on an elementary abelian group of order a power
of some prime $`p_i`$ common to the sort. In fact here $`\gamma_i=\delta_i^*`$,
and its classes modulo $`\delta_i`$ are intact because $`\gamma_i\le\tau_x`$.
Linearity of the fork gives a compatible parallelogram relation on
the class. Using any origin, $`w`$ is additive there by preservation
of parallelograms and idempotence. Its single-entry homomorphisms
are equal by WNU, and their sum is the identity by idempotence.
Thus each is invertible. The one-exception law $`f_0^2=f_0`$ now
forces each to be the identity. In particular $`p_i\mid s-1`$.

### Encoding incidences

Replace each variable $`x`$ by one coordinate per incidence $`(x,c)`$, with
domain $`B_i`$, in the original block of $`x`$. Add the joint image row
of $`K_x`$ on all these coordinates. For each row $`c`$ of $`J`$ impose the
image of its restriction to $`\prod_{x\in c}K_x`$ on the corresponding
incidences. These rows are compatible, meet at most $`r`$ blocks, and
receive the projected stable family. Write $`T`$ now for the incidences
of $`z`$, $`P`$ for their joint image row, and $`\alpha\in P`$ for the image
of $`a`$. The support on $`T`$ is precisely $`P`$, by full support on $`K_z`$.

A solution of the encoded instance taking $`\alpha`$ on $`T`$ would lift
to a solution of $`J`$ through $`a`$. Choose any representative in $`K_x`$
of the joint image at each $`x`$, taking $`a`$ at $`z`$. Rectangularity
permits changing the witnesses of every row to those representatives
since each change stays within its own fork. We seek a contradiction
by producing such a solution.

Let $`\pi_i`$ denote projection modulo $`\eta_i`$ in this encoding.
The quotient is exactly the restriction of the preceding quotient
instance to the selected component. Let $`\Lambda`$ consist of all
tuples $`b`$ for which $`\pi b`$ solves the quotient and $`b_T\in P`$.
Then $`\Lambda`$ has full unary projections and $`\Lambda_T=P`$.
Indeed use the quotient solution proved above through any label
of $`K_x`$ and lift its incidences at $`x`$ by that label. At each other
variable choose a lift from its joint image row. Since each row and
$`P`$ are compatible, $`\Lambda`$ is closed under coordinatewise $`w`$.

### A polynomial retraction fixing the chosen pin

Let $`\mathcal M`$ be the monoid of compositions of coordinatewise
applications of $`w`$ with one common moving place and with each other
argument an element of $`\Lambda`$. These maps preserve $`\Lambda`$, and
on $`T`$ act on $`P`$. From every member of $`P`$ some map takes it to
$`\alpha`$. Take a representative in $`K_z`$ and reach $`a`$ by a chain
of one-place translations there, possible since the accessible set
is a nonempty ideal and $`a`$ lies in the least ideal. At every step
lift the parameters' images on $`T`$ to elements of $`\Lambda`$.

Every component $`g_i`$ of $`g\in\mathcal M`$ is injective on each
$`\eta_i`$-class. Indeed this holds for one-place translations.
Equality on two congruent arguments transfers by centrality to
all other choices of parameters, including those in the same
class, where the sum formula gives injectivity. Compatibility then
gives injectivity on classes for the compositions.

A common positive power of $`g`$ preserves every row. For a row $`C`$
replace each parameter tuple in the expression for $`g`$ by a legal
row tuple in the same respective classes, giving a row-preserving
map $`h_C`$. This is possible since the parameters are quotient
solution lifts. On coordinate $`i`$ of $`C`$, $`g_i`$ and $`h_i`$ induce
the same self-map on the $`\eta_i`$-classes, and both are injective
on each class. Pick a periodic class for that self-map. Suitable
positive powers of both maps act by permutations on it, so a
common positive power acts there as the identity. Now the two
powers are the same term with entrywise congruent parameters and
agree at one input. By centrality they agree on the whole sort.
Taking a common multiple of the powers over all rows and positions
proves the assertion.

Among elements of $`\mathcal M`$ fixing $`\alpha`$ on $`T`$ choose one minimizing
the sum of coordinate image sizes, and take a positive idempotent power $`\rho`$
that preserves every row. A sufficiently divisible exponent achieves both
conditions and retains minimality. Write $`E_i=\rho_i B_i`$. **Every
$`g\in\mathcal M`$ is injective on each $`E_i`$.** Indeed choose $`h\in\mathcal M`$
taking $`g_T(\alpha)`$ back to $`\alpha`$. Then $`h g\rho`$ is eligible for the
minimum, which precludes any coordinate loss. In particular $`\rho g`$ maps each
$`E_i`$ bijectively onto itself.

Restrict each row to the product of the $`E_i`$. The stable family pushes
forward by $`\rho`$ at the original width with the same pinned marginal at $`T`$.
The congruences $`\eta_i`$ restricted to $`E_i`$ are central for $`\rho w`$ and its
terms because every operation here is polynomial in the original $`w`$ with
parameters. They may be zero. Every label in each $`E_i`$ is realized by a lift
of a quotient solution of the restricted system. Indeed choose the label at
$`i`$ in $`\Lambda`$ and apply $`\rho`$, which fixes that value. A rowwise legal lift
witnessing a quotient equation maps under $`\rho`$ to a restricted legal lift
since $`\rho`$ preserves rows and respects $`\eta`$. The same reasoning applied to
a member of $`\Lambda`$ through $`\alpha`$ gives a lift $`v`$ of a quotient solution
through $`\alpha`$.

The operation $`\rho w`$ is idempotent WNU on the restricted sorts. Every
one-place translation is a permutation. For any chosen parameters in one
$`E_i`$, lift them independently to $`\Lambda`$ using full unary projections. The
translation is the restriction of the $`i`$-coordinate of $`\rho g`$ for the
corresponding generator $`g`$. Balanced composition to specialize the WNU
preserves this property, since the unique path from the moving input to the
root composes such permutations. Write $`w'`$ for this special operation, of
arity $`s'`$ a power of $`s`$. Its one-exception maps are idempotent permutations,
hence identity. Therefore

```math
M(x,y,z)=w'(x,z,y,\ldots,y)
```

is globally Mal'tsev, and every $`M(-,a,b)`$ is a permutation. No second
quotient induction is needed.

### Preserving the pin in the central step

On the restricted sort $`E_i`$ each remaining $`\eta_i`$-class is
an entire old class. Indeed $`\rho_i`$ is idempotent and injective
on each class, so on a class meeting its image it acts as identity.
Thus $`\rho w`$ is still the $`s`$-ary sum on each nonsingleton class,
and $`w'`$ is the $`s'`$-ary sum. On such a class $`M(x,y,z)=x-y+z`$.
For $`a\mathrel{\eta_i} b`$ in this class the central translation
$`\tau=M(-,a,b)`$ acts on the class by adding $`b-a`$. Hence $`\tau^{p_i}`$
fixes $`a`$. It commutes with each $`M(-,a,z)`$ by the
[central translation identities](central.md#central-translations),
so fixes every $`z\in E_i`$. The translations commute with one another,
giving a group of exponent dividing $`p_i`$. When all classes are
singletons the group is trivial. Each occurring prime $`p_i`$ is at
most $`n`$ and divides $`s-1`$, so $`p_i\nmid\ell`$.

Over the integers use [integer lifting](sylow-layers.md), whose width
requirement is at most $`k_I`$ with the same refinements, by the
[relative bound](relative-taylor.md) when applicable. Over the prime fields extend $`\alpha`$
to a surviving tuple on its whole block and take the witnesses there.
For each occurring prime $`r-1+L_{p_i}(n)\le k_L`$, so apply the
[central lifting lemma](central.md#the-lifting-lemma). Both results
apply with the lift $`v`$ and prescribed tuple $`\alpha`$ and give
a solution through $`\alpha`$ on the restricted domains. This is the
desired contradiction, proving the many-sorted assertion.

For the stated set $`\Pi(T)`$ choose $`\ell\ge3`$ divisible by every prime
at most $`n`$ outside $`\Pi(T)`$ and no prime in $`\Pi(T)`$. For example take
the square of the product of the former primes if there are any, and
otherwise take a prime greater than $`n`$. The
[prime test](coefficient-rings.md#the-prime-test) supplies this WNU.
Singleton blocks now give the claimed upper bound. $`\square`$

## Sharpness for common prime-field witnesses

Fix $`r\ge3`$, $`n\ge2`$, and choose $`p\le n`$ maximizing $`L_p(n)`$.
The [abelian addition theorem](abelian-width.md) for the cyclic
group of order $`p L_p(n)`$ gives least width $`r-1+L_p(n)`$ using
the product of all prime fields of characteristic at most $`n`$.
A table over this product is exactly a simultaneous choice of
separate witnesses on the same family.

Enlarge the domain to size $`n`$, adding unary relations for group
membership and all singletons, and keeping the addition relation
within the group. Extend the Mal'tsev operation $`x-y+z`$ to mixed
arguments by the identities $`m(x,y,y)=m(y,y,x)=x`$ and any choice
elsewhere. It preserves every relation and witnesses Taylor.
Require group membership on all variables of the smaller template's
obstructions. All sets and witnesses persist, so the lower bound
holds for the enlarged template, including if fewer primes are
tested. This proves sharpness.

## Necessity of each prime

For completeness, here is a direct obstruction for the prime-field
test. The spectrum agrees with [PW-S, §2](../references.md#pw-s).
Fix $`p\in\Pi(T)`$ and any proposed width $`k`$. Over $`\mathbb F_p`$ take
the complete bipartite graph with both sides of size greater than
$`2w`$, where $`w=3k+3`$. Use one field variable per edge and prescribe
a sum at every vertex, choosing the totals on the two sides different.
This is insoluble. For vertex contexts take all assignments of full
stars satisfying the observed sums and agreeing on shared edges.
They restrict onto smaller contexts up to $`2w`$ vertices, since each
new star can correct its sum at a fresh neighbor. For any pin on at
most $`w`$ vertices, uniformly average the extensions of the pin to
the union with the observed vertices and then project. These nonempty
affine spaces have sizes powers of $`p`$ and the restrictions have equal
fiber sizes. The result is compatible and pinned over every prime
field other than $`\mathbb F_p`$, on a common family.

Express each sum by ternary addition on private running sums, with
the initial zero and final charge pinned. The new variables are
functions of single stars, assigning each edge to one endpoint. This
gives stable families at width $`w`$ on the individual variables.
Whenever an equation is visible, the necessary endpoint stars agree,
so all surviving tuples are legal.

Use the [affine section](coefficient-rings.md#the-prime-test) for $`p`$.
Choose $`v\in V`$ nonzero and a linear functional on $`V`$ taking $`v`$ to
one. Represent each field value $`i`$ by a fixed element of $`B`$ over
$`iv`$. Use the primitive-positive definitions of membership in $`B`$ and
the pullback of addition on $`V`$, with named constants for the pins.
Every solution would yield a field solution by applying the linear
functional. Conversely for every legal local tuple choose witnesses to
its definition using the fixed representatives. The definitions may
be chosen with the original variables as distinct output positions
before substitution. Indeed the columns of (2) there are distinct,
so the [direct-power construction](converse.md#preserving-a-unary-observation)
does not identify outputs. Use fresh variables for each occurrence.

Each new variable now reads a function of at most three old variables.
On a $`k`$-context take the image of the old sets on the union of these
read scopes and push the witnesses for a preimage of each pin. This
works as for coordinate maps, since the unions are nested on
restrictions and have size at most $`3k`$. To check a visible primitive
fact one may first extend the old tuple to the whole defining occurrence,
costing at most three more variables within $`w`$, so the fact holds by
the chosen witnesses. This constructs an accepted unsatisfiable instance
for any selection of primes omitting $`p`$, proving necessity.

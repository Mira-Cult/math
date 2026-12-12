# Cosets with only prime-order comparisons required

The [arbitrary-row criterion](row-finite.md) assumed the presence
of all unary and binary cosets. Here we weaken the binary hypothesis.
Keep its finite family $`\mathcal G`$, saturated test and specified
nonzero mass $`u\in M`$. Include all unary cosets and just the following
required binary rows. For subgroups $`H,K`$ of any two sorts, a prime
$`l`$ and surjective homomorphisms $`\chi:H\to C_l`$, $`\psi:K\to C_l`$,
include every coset of

```math
\{(h,k)\in H\times K:\chi(h)=\psi(k)\}.
```

All other cosets in any arities are optional. Write pp for definability
by a finite conjunction of allowed rows and equalities with existential
quantification, respecting sorts.

## Sections and the criterion

Use the following additional sorts. In an original sort take a
coset $`U b`$ and $`Z\trianglelefteq U`$ for which the equivalence

```math
E_Z(xb,yb)\quad\Longleftrightarrow\quad
                  xy^{-1}\in Z,\qquad x,y\in U
```

is pp on the original sort, restricted to $`U b`$. Use $`K=U/Z`$
with the reading $`x b\mapsto xZ`$. Keep this presentation, including
the chosen origin $`b`$, as part of the sort. A relation on these
sorts is pp when its **full preimage** under the readings is pp.
Write $`\mathcal P`$ for all pp coset rows on these sorts. Say
$`N\trianglelefteq K`$ is available if $`E_N`$ on $`K`$ is pp. In
particular equality and the full equivalence are available, and
availability is closed under intersections.

For every sort $`K`$ and every nontrivial elementary abelian normal
$`p`$-subgroup $`N`$ test pp-definability of

```math
P_N=\{(z,az,bz,abz):z\in K,\ a,b\in N\}.                 \tag{1}
```

It is a subgroup by normality and commutativity of $`N`$. If so
include $`p`$ in $`J`$, and put in $`B_p`$ the prime $`p`$ and every
prime divisor of $`|K:C_K(N)|`$. Take the union over all successful
tests for each $`p`$.

**Theorem.** All conclusions of the
[arbitrary-row theorem](row-finite.md#the-two-tests) hold with
these $`J,B_p`$ and with $`\mathcal P`$ in place of $`\mathcal C`$.
In particular a finite saturated level suffices precisely when
$`u`$ has finite divisibility height at every $`p\in J`$ and the
$`B_p`$ are pairwise disjoint. The same criterion holds on original
variables with local legality at bounded arity. The bounds involving
$`\mu`$ now use the pp coset rows on the indicated sorts.

There are finitely many group and relation tests in (1). For a
finite signature even pp-definability of the required preimages
is decidable. Given a nonempty candidate relation of size $`s`$,
use a variable at every word of length $`s`$ in each original sort.
Post every allowed row on every list of words satisfying it in
each coordinate. Use the columns of the candidate as the free
variables, allowing equalities when columns repeat. The resulting
pp relation contains the candidate by coordinate projections.
If the candidate is pp, every solution preserves it, by applying
the solution to the witnesses in all $`s`$ rows of its defining
formula. Thus equality is the desired test. No algorithm for a
language given by an arbitrary infinite collection is asserted.

## Using the presentations

The level on $`\mathcal P`$ equals the original level, by the
[same one-slot transfer](row-finite.md#passing-to-sections-and-readings)
with a pp formula as the local replacement. Choose one representative
per label at a variable, and existential witnesses independently
for each row tuple with these representatives. All unary membership
rows are available. Equality rows can be eliminated by identifying
variables. For this step, their two arrow laws make the corresponding
slot distributions identical with every other source slot fixed.
Thus retaining one representative per equality class preserves
all list laws, by replacing one slot at a time.

Here are the closure details used in the proof.

* All unary cosets on the new sorts are available. Restricting
  a sort to any coset of a subgroup and identifying it with that
  subgroup by right translation gives another such sort, since
  one restricts the original equivalence to the preimage coset.
  All prime-order comparisons are available by pulling them
  back to the preimage subgroups and translating.
* A quotient by an available normal gives another such sort by
  taking the preimage normal subgroup. Taking row images in
  these quotients, even with one input supplying several outputs,
  is pp by existential quantification and the equivalences.
  The joint image of the quotient maps is pp as well.
* Right translating labels by a fixed element is implemented by
  changing the origin. In reducing an instance, change origins
  consistently at all occurrences of each variable. For a
  calculation on one isolated row one may choose origins separately
  for each position. In particular translating by a row tuple makes
  the row a subgroup in the new presentations. If a position
  projects fully, one can leave its origin unchanged by taking a
  tuple whose value there is the identity.
* An affine isomorphism graph which is pp transports available
  normals bijectively. Indeed for $`y=\alpha(x)b`$ one has
  $`yy'^{-1}=\alpha(xx'^{-1})`$ for two pairs. Use existential
  quantification on two copies of the graph. This graph also
  transports (1), with $`N`$ mapped by $`\alpha`$.

## Lower bounds from the parallelogram

Projecting (1) gives $`E_N`$. Fix $`z=1`$ and restrict $`a,b,ab`$
to one line in $`N`$. This gives ternary addition at $`p`$.
For $`q\ne p`$ dividing the indicated action order take a $`q`$-element
$`g\in K`$ acting with order $`q`$ on $`N`$, by lifting a Sylow subgroup
and taking a power. Choose a nontrivial simple constituent $`W\le N`$
for this action, by averaging. In (1) restrict $`z`$ to
$`\langle g\rangle`$ and all other entries to $`W\langle g\rangle`$,
then forget $`z`$. This gives

```math
(x g^j,y g^j,(x+y)g^j),\qquad x,y\in W.
```

Here $`j`$ ranges modulo the order of $`g`$, possibly larger than $`q`$.
These are pp cosets, and all restrictions use unary cosets.

Use the [sparse graphs](row-finite.md#lower-bounds) with these
relations. The exceptional charge at quotient $`t`$ uses
$`t=j\bmod q`$. It is still a unary coset, translating
$`\langle g\rangle`$ on both sides by the same vectors as there.
The final comparisons use only the homomorphisms to $`C_q`$,
including a sign and a translate in the ordinary addition case.
When constructing the tables at $`t=0,1`$, take those exponents
themselves throughout. All impossibility and table arguments are
unchanged. This proves necessity and the sparse lower bounds.
The replacements have fixed size. Equality atoms may be eliminated
inside each ternary formula without identifying distinct public
variables, since no two of its public labels are required equal
on all legal tuples. The final unary and binary rows lift directly.
Thus bounded occurrences persist.

## Joint determination with available normals

Replace unique minimal normal everywhere in the
[joint determination argument](row-finite.md#joint-determination-in-one-row)
by unique nontrivial minimal **available** normal. Suppose a row
projects fully at such a $`K`$, with minimal available normal $`N`$.
Use the subgroup presentation leaving this position unchanged.
The normal subgroup supported at that position alone is available.
Indeed its equivalence asks for two row tuples with the same labels
at every other position. Thus if it is nontrivial it contains $`N`$.

Otherwise the other labels jointly determine the label at $`K`$.
Assume no one of them determines it. Take a minimal determining
list and obtain the graph $`f:U\to K`$ and the single-position
subgroups $`L_j`$ of $`U`$ as in that argument. Each nontrivial
$`f(L_j)`$ is available. Its equivalence asks for two graph tuples
whose inputs agree away from $`j`$. Hence all these images contain
$`N`$, and choosing two different positions gives commutativity of
$`N`$.

In fact (1) is pp. Use four copies of the graph with inputs in
a two by two array. Vary one of the chosen positions with the
row of the array and the other with the column, keeping every
remaining input the same. Require all four outputs equivalent
under $`E_N`$. Starting at an input $`v`$ with output $`z`$, changing
one position multiplies $`v`$ on the left by an element of the
corresponding $`L_j`$. These two changes commute. Their images
can be chosen independently and arbitrarily in $`N`$, giving
exactly (1).

For every positive integer $`m`$, (1) now gives the equivalence for
$`mN`$ in additive notation on $`N`$. In the fibre through $`z`$ take
$`y\in Nz`$, put $`w_0=z,w_1=y`$ and impose
$`(z,w_i,y,w_{i+1})\in P_N`$ up to $`w_m`$. The pairs $`(z,w_m)`$
are precisely this equivalence. For a prime $`p`$ dividing $`|N|`$
the image $`pN`$ is proper, so it is trivial by minimality.
This proves that $`N`$ is elementary abelian, $`p\in J`$ and its
action is supported on $`B_p`$, exactly as required.

## Applying the arbitrary-row proof

The [one-prime step](row-finite.md#finiteness-on-one-set-of-primes)
uses two further observations.

* A noncyclic Sylow $`q`$ of a sort has a quotient $`\mathbb F_q^2`$.
  On a cyclic subgroup of order $`q`$ define addition by comparing
  three labels with the two coordinates and their sum on one
  auxiliary variable in that Sylow subgroup. These are allowed
  prime-order comparisons, and the subgroup restrictions are
  unary. This gives (1) on the cyclic sort with $`N`$ the whole
  group, by equating the sums of opposite corners. Thus $`q\in J`$.
* For $`q\notin J`$, passage to a Sylow $`q`$ of a row subgroup
  uses just individual restrictions, after choosing origins.
  In the smallest projection not determined by its pairs the
  quotient at one position by its single-position kernel is
  available as above. It is cyclic of $`q`$-power order, so its
  available normals form a chain, with a unique nontrivial
  minimal one. The preceding joint determination argument forces
  $`q\in J`$, again a contradiction.

Consequently the prime-field moment assertion and coefficient
reduction give finiteness of the present $`\mu`$, with exactly the
same repeated-position and unbounded-arity argument as before.

Use the [mixed-prime step](row-finite.md#the-mixed-prime-argument)
with available normals throughout its reductions of the variable
sorts. Distinct minimal available normals have trivial intersection
by closure. Hence splitting into two quotients still works. Graph
transport preserves the unique minimal available normal and
admissibility. Where the homogeneous proof requires independent
freedom, the preceding joint determination argument supplies it.
All restrictions, graph rows and quotient rows used there are
pp by the closure details above. This applies also to the
restrictions of lifted rows to preimages and Hall subgroups.
The homogeneous subgroup of a lifted coset used in the incidence
calculation is needed only for that group calculation. It need
not be added as a constraint.

One change concerns the [Hall pair lifted in a full graph component](binary-finite.md#the-remaining-action-case).
The available kernel need not be an ordinary minimal normal,
so it might involve primes on both sides. In the $`B`$-separable
case, take the preimage of each prescribed Hall subgroup separately
and choose a Hall subgroup there for the same part. It maps onto
the prescribed one by coprimality of the index and is a Hall
subgroup of the restricted domain, again by the index.
Such Hall subgroups exist in every $`B`$-separable group.
Indeed an ordinary minimal normal has order supported on one
part, by the simple-factor argument there. Induct in the quotient,
taking full preimage when the normal subgroup has the desired
primes and a coprime complement in the preimage otherwise.
Transport the two choices along the component as before. Both
factors of a restricted row tuple satisfy its quotient row and
graph constraints, so independent freedom of the entire available
kernel again puts them in the row.

In the remaining proof all uses of normal subgroups inside
incidence calculations, residuals and correction groups are
ordinary group arguments. The smaller variable domains resulting
from those corrections are obtained just by unary restrictions.
The final induction projects only by available normals and makes
the base rows homogeneous by one solution, changing origins
consistently as specified. For each projection along a chain of quotients
choose the origins by first fixing a representative at the largest
sort and then taking its images. Thus all instances for which the
argument invokes a level bound use pp coset rows on the indicated
sorts. The same induction proves the asserted bounds. $`\square`$

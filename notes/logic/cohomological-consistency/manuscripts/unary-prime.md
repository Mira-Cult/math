# Prime coefficients with arbitrary cosets beyond the unary rows

Take any finite nonempty family of finite variable groups and
any collection of cosets containing all unary cosets. No binary
rows are required. Use the [pp sections](pp-sections.md#sections-and-the-criterion)
and let $`J`$ be the primes where their parallelogram test succeeds.
Equivalently test pp presentations of ternary addition on a section
of prime order. Indeed a parallelogram gives addition on a line
by fixing its origin, and addition gives the parallelogram by
equating the sums of opposite corners.

**Theorem.** A finite saturated level suffices for mass one over
$`\mathbb F_p`$ exactly when $`J\subseteq\{p\}`$. The same criterion
holds for any specified nonzero mass in any abelian coefficient
group killed by $`p^e`$, $`e\ge1`$. For a bounded arity collection
the criterion holds also on original variables with local legality.

More generally if $`J`$ is empty every nonzero mass in any abelian
group works, uniformly in coefficient group and mass. If $`J=\{p\}`$ a finite
level works for a specified nonzero mass $`u`$ in an abelian group
$`M`$ exactly when $`u\notin p^e M`$ for some $`e\ge1`$. In all these
statements the saturated conclusion permits unbounded row arity.
The one-prime upper bound also gives the
[prime-field moment assertion](binary-prime.md#rows-and-moments)
with its single-row vanishing hypothesis, including passive labels.

The lower bounds already follow from the
[ordinary addition construction](row-finite.md#lower-bounds)
and pp transfer. A mass divisible by every power of a tested
prime gives a linear obstruction. In particular this applies at
a tested $`q\ne p`$ with coefficients killed by $`p^e`$.
When $`J`$ is empty the [graph induction](row-finite.md#the-mixed-prime-argument)
on available normals from the [pp proof](pp-sections.md#applying-the-arbitrary-row-proof)
suffices at level $`1+b`$, with $`b`$ as there. Indeed the joint
determination argument uses no comparisons, so no minimal
available normal needs the separate lifting step.

We prove the field assertion for $`J\subseteq\{p\}`$. The
[passage from row letters to single-row vanishing and coefficient
reduction](row-finite.md#finiteness-on-one-set-of-primes)
then applies without further assumptions. The diagonal restrictions
for repeated positions there use equality, which is pp. It remains
to justify the moment assertion with the present generality.

## Restricting to prime-power subgroups

For a coset relation on the original sorts impose the following
property. For every prime $`q\ne p`$ and every product of cosets of
$`q`$-subgroups in the respective sorts, its intersection with that
product must be pp whenever nonempty. We call this property
local pp-definability. It holds for all pp coset rows because the
individual restricting cosets are unary.

Local pp-definability is closed under pp constructions on cosets
with nonempty result. For conjunctions first restrict all variables
to the prescribed cosets, then intersect the pp restrictions of
the individual rows. Repeated positions are handled by equality.
For projection, restrict the visible variables to the given cosets.
If the result upstairs is nonempty, it is a coset $`H b`$, and
the projection of $`H`$ is a $`q`$-group. A Sylow $`q`$-subgroup of
$`H`$ maps onto this whole projection. Thus also restricting each
hidden position to the projection there of that Sylow subgroup,
translated by its entry of $`b`$, leaves the visible projection
unchanged. The resulting restriction upstairs is pp, proving
the claim by projection.

A key extra closure holds. Any subcoset of $`p`$-power index in a
locally pp-definable coset is locally pp-definable. Indeed fix a
product of $`q`$-subgroup cosets meeting the subcoset, and choose a
tuple $`b`$ in this intersection. Write the two cosets as $`K b`$
and $`H b`$, with $`K\le H`$ of $`p`$-power index. Write the product
as $`T b`$. Extend $`K\cap T`$ to a Sylow $`q`$-subgroup $`Q`$ of $`K`$.
It is also Sylow in $`H`$. Thus

```math
H\cap\prod_i\operatorname{pr}_i Q=Q
```

by maximality, as the product on the left is a $`q`$-group.
Consequently $`Q b`$ is pp. Its intersection with $`T b`$ is exactly
$`(K\cap T)b`$, proving the assertion.

## Sections for the moment induction

Use the [same presentations and closure rules](pp-sections.md#using-the-presentations),
now with local pp-definability in place of pp throughout, omitting
the claim about prime-order comparisons. In particular the
equivalence defining a section is required only to be locally
pp-definable on the original coset. On section sorts the condition
on rows refers to their full preimages. The two closures just
proved pass to these rows. For the index closure, taking full
preimages preserves the index by surjectivity. We do not transfer
obstructions by these enlarged presentations.

Again call a normal available if its equivalence satisfies this
local condition. Suppose a position with full projection has a
unique nontrivial minimal available normal $`N`$. If its label is
determined jointly but by no one other label, the
[four-copy argument](pp-sections.md#joint-determination-with-available-normals)
makes $`N`$ elementary abelian of some characteristic $`l`$ and
makes its parallelogram locally pp-definable. Necessarily $`l=p`$.
Otherwise choose a line in $`N`$. In the presentation $`K=U/Z`$
on $`U b`$, choose an $`l`$-subgroup $`Q`$ of $`U`$ surjecting onto that
line, using a Sylow subgroup of its preimage. Restrict all four
representatives to $`Q b`$. The parallelogram is now genuinely
pp on representatives, as is the defining equivalence on $`Q b`$.
This gives a pp section of order $`l`$ with the parallelogram, so
$`l\in J`$, a contradiction.

Also, if a minimal available normal $`N`$ is a $`p`$-group then
it is elementary abelian. Every normal of the variable group
contained in $`N`$ is available, since its equivalence has
$`p`$-power index in that for $`N`$. Thus $`N`$ is an ordinary
minimal normal $`p`$-subgroup, as required.

## The moment assertion

Apply the [prime-field induction](binary-prime.md#proof-of-the-moment-assertion)
to the locally pp-definable rows on the enlarged sections. Its
bounds and proof carry over as follows.

* Split groups with distinct minimal available normals as there.
  The joint image is injective and its binary row is obtained
  by projection using the two available equivalences.
* At a unique minimal available normal that is not a $`p`$-group,
  the preceding joint determination argument supplies precisely
  the independent freedoms after graph identifications within
  each row. Graphs of full affine isomorphisms transport available
  normals using the graph and its converse. The constraints
  enforcing the prescribed readings on a component are obtained
  by composing these graphs, restricting to the root coset and
  applying the quotient maps. They are therefore locally
  pp-definable. The point transport, passive copies and recovery
  through degree $`2d`$ are unchanged.
* Every remaining group of maximum order has an elementary
  abelian normal $`p`$-subgroup as above. In the
  [elementary abelian lifting](binary-prime.md#elementary-abelian-lifting)
  the images under these available quotients and the intersection
  giving the solution coset satisfy the closure rules. The
  small-coordinate degree calculations hold on arbitrary groups.
  The [affine orbit lemma](binary-prime.md#an-affine-orbit-lemma-for-the-induction)
  only needs closure under unary coset restrictions in the
  visible steps, and under subcosets of $`p`$-power index in
  the transitive steps. The latter follows from the extra
  closure just proved. All calls of that lemma thus continue
  to use the allowed rows.

This verifies every use of the previous Sylow and row hypotheses,
proving the assertion and the theorem. $`\square`$

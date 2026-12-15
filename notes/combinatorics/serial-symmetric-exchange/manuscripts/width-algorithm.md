# Constructing the exchange at branch-width three

**Theorem.** Given a matrix representation over a field of specified
characteristic, the two bases and the specified occurrence, the
[prescribed-last theorem](width-fields.md) has a deterministic
algorithm using polynomially many field operations, equality tests
and ordinary combinatorial operations. The matroid is promised to
have branch-width at most three. A decomposition need not be supplied.
This is an arithmetic complexity bound. It does not bound coefficient
growth for rational representations.

There are two issues. We explain how to find the initial reductions
and a suitable tree, even using only an independence oracle for that
part. We then specify the order of the recursive calls in the proof,
so that their sizes give a polynomial bound.

## Reductions and a tree

As in the [reductions](binary-last.md#reductions), remove elements
outside the two bases and contract their common elements, retaining
the information needed to lift the order. Thus $`E=A+B`$ is partitioned
into bases. Write $`n=|E|`$, and put
```math
 d(S)=2r(S)-|S|,\qquad \lambda(S)=r(S)+r(E-S)-r(E).
```
Ranks at most three have the elementary solution in the
[characteristic-two proof](bw-three.md#the-tree-and-its-boundary-spaces)
over any field.

Here is an oracle procedure for finding the relevant low-rank cuts.
Write
```math
 e_A(S)=r(S)-|A\cap S|,\qquad e_B(S)=r(S)-|B\cap S|.
```
Each is nonnegative, and
```math
 d(S)=e_A(S)+e_B(S),\qquad
 \lambda(S)=e_A(S)+e_A(E-S).
```
We can impose any constant number of conditions $`e_A(S)=i`$,
$`e_B(S)=i`$, or their versions on $`E-S`$, where $`0\le i\le2`$.
We may also prescribe the side of individual labels and require
given groups of labels to stay together.

Indeed for $`e_A(S)=i`$ enumerate sets $`C\subseteq B`$,
$`J\subseteq A`$ of size $`i`$ for which $`A-J+C`$ is a basis.
Require $`C\subseteq S`$, $`J\subseteq E-S`$. For every $`b\in B-C`$
require
```math
 b\in S\quad\Longrightarrow\quad
 \text{each label of } A-J \text{ in the support of } b
 \text{ at } A-J+C \text{ belongs to } S .
```
Then $`(A\cap S)+C`$ is independent and spans $`S`$, giving equality.
Conversely choose $`C`$ to extend $`A\cap S`$ to a basis of $`S`$ and
extend this basis of $`S`$ to a basis of $`E`$ with more labels from
$`A`$. This gives one of the enumerated choices, and all the implications
hold by the fundamental circuit property.

Enumerate similarly for the remaining conditions. For the complementary
side reverse each implication between memberships. Requirements to
stay together give implications in both directions. For fixed
enumerated sets, take the closure of all required members of $`S`$
under these implications and check that no forbidden member has
entered. This finds a solution if there is one. Lower bounds of a
constant on the two side sizes can be imposed by guessing that many
required labels.

Thus we can apply the [tight and defect-one reductions](regular-last.md#the-reduction)
whenever possible, using side sizes at least two for defect zero
and at least three for defect one. Both reductions use two recursive
calls on smaller minors. Henceforth $`d(S)\ge2`$ whenever both sides
have size at least two. Then $`\lambda(S)\ge2`$ for these cuts, with
equality forcing $`d(S)=d(E-S)=2`$ and both sides even.

### Forcing a cut

Given a cubic decomposition of width at most three and any cut
$`S,T`$ with $`\lambda(S)=2`$, $`|S|,|T|\ge4`$, we can arrange to
display that cut. This also works if some groups of leaves on
each side already form subtrees separated by single edges and
must continue to do so.

In the subtree spanned by the leaves of $`T`$, suppress degree-two
vertices. There is an internal edge with at least two leaves on each
side since there are at least four leaves. Subdivide a corresponding
edge in the original tree and attach one new leaf representing $`T`$.
Retain just $`S`$ and the new leaf, suppressing degree-two vertices.
Every cut away from the new leaf comes from a side $`Z`$ of an old
edge with $`|T-Z|\ge2`$. Its new side represents $`S\cap Z`$. Thus
```math
 \lambda(S\cap Z)\le
 \lambda(S)+\lambda(Z)-\lambda(S\cup Z)\le 2,
```
by submodularity and $`\lambda(S\cup Z)=\lambda(T-Z)\ge2`$.
The new leaf cut itself has width three. The subdivision could not
have been inside any of the prescribed $`S`$ subtrees, since the
chosen edge splits the $`T`$ leaves. Thus those subtrees are retained.
Construct the tree on $`T`$ with one leaf for $`S`$ in the same way.
Join the two trees at their new leaves, removing the new leaves.
This proves the assertion.

### Finding the decomposition

Work recursively with a partition of the original ground set into
groups, initially singleton labels. The promise at a node is that
some decomposition displays each group as a subtree. We seek the
tree on the groups, evaluating cuts on the original labels.
For at most six groups enumerate the constantly many cubic trees.

With more groups there is a cut of such a tree having at least
three groups on each side. Indeed contract the group subtrees to
leaves and choose a vertex with at most half of the leaves in
each component of its complement, by moving toward a larger
component until none exists. A largest component contains at least
one third of the leaves. The cut at this component has the desired
property. Both sides have at least four original labels by parity.
With the oracle procedure find *any* cut of connectivity two having
at least three groups on each side, keeping groups together.
One only needs to guess three group representatives on each side.
Both sides automatically have at least four labels.

The forcing argument proves that we may take the chosen cut.
Solve separately with all groups on each side merged to one
group for the opposite call. Each call still uses the same original
matroid, and the forcing argument uses an original tree before
contracting groups. Thus the promise continues to hold even when
a single group represents many labels. Join the resulting trees as
above. If there are $`j`$ groups the child counts sum to $`j+2`$,
and each is smaller than $`j`$. The quantity $`j-2`$ is additive, so
only linearly many calls are needed to obtain the tree.

## Scheduling the exchanges

Representations of minors, duals, boundary spaces, projections and
augmentations use ordinary linear algebra. All directions demanded
by the proofs come from joins and intersections of given spaces
or from actual active labels. When an exchange on a smaller instance
has no required last label we may specify one arbitrarily.
A first label is obtained by reversing a last-label exchange.

We describe the recursive calls for a partition instance of size
$`n\ge8`$. At most two smaller exchange instances need to be solved,
of total size at most $`n+4`$. The earlier tight and defect-one
reductions already have this property, since in the latter reduction
the minors have sizes $`|S|+1,|E-S|+1`$.

In characteristic two the proof chooses a side $`T`$ of four, six
or eight labels. All local orders there can be found by testing the
constantly many possibilities. The
[equal-count substitution](bw-three.md#equal-counts) requires one
recursive call on the exterior with at most two extra columns.
It uses this same order for a direct reversal or for a substitution
with transfers. With unequal counts, choose the applicable
[availability test](bw-three.md#unequal-counts) before the recursive
call. This uses the exterior directions after moving $`h`$ if it is
active, and the local orders on $`T`$. Then solve just the indicated
augmented or projected exterior instance. In either case all remaining
work on $`T`$ can use enumeration, even for a projection onto a
quotient by one point.

For characteristic different from two use the
[branch induction](width-fields.md#induction-up-the-branches).
Root and regroup as there. Go up the tree until one of the two
assertions of the induction fails or we reach the root. For the
transfer orders in the first assertion there is no search.
A balanced pair has its transfer order. A larger balanced branch
with the stated geometry has two balanced children, all directions
avoiding the common point. Either child can be held at either end,
so concatenate the two child transfer orders as in the proof.
All these orders, the child counts and the point tests can be
computed in polynomial time.

Here is how to handle the cases where recursive exchange calls
can arise.

* A nonpair high in $`A`$ gives an available pair of distinct entries
  by the explicit local orders. This needs just the augmented
  exterior call.
* On a balanced branch with balanced children violating the stated
  geometry or direction condition, take the exterior exchange on
  the projection or augmentation used in the equal-count substitution.
  If the chosen reversal needs a projection of the branch at equal
  exterior directions, solve it then. If instead a transfer order
  is needed, its construction uses at most a projection of one
  child. We need only one of these two local calls. The necessary
  choice between direct reversal and transfers is determined by
  the exterior order, including in the case of a change of both
  exterior directions.
* For a balanced branch with unbalanced children, or in the
  unbalanced root case, we may need the
  [common-point argument](width-fields.md#avoiding-a-common-point)
  on a branch $`U`$. Before any exterior call check its condition
  directly. For $`|U|\ge4`$ compute $`v_w`$ for every active $`w`$.
  There is at least one, supplied by a transfer order in the balanced
  child. The condition can fail only if all these pairs have the
  same two distinct entries up to order. If that happens, the
  proof gives an exchange of the whole instance immediately. It
  uses one call on the unbalanced child of $`U`$ augmented by two
  columns and one on the exterior of $`U`$ augmented by two columns.
  Their total size is at most $`n+4`$. For a pair $`U`$ the exception
  is handled directly at the root.
* Thus in the remaining balanced case with unbalanced children,
  take one exterior call for the balanced branch. A direct reversal
  with equal exterior directions may use a projection of the branch.
  Otherwise the specified points determine whether to augment or
  project $`U`$. For equal forbidden points the required active
  label can be read from the preceding check, choosing which of
  the two orientations to use. A transfer order only needs the
  indicated augmentation of $`U`$. Again only one local call, on a
  projection of the branch or on $`U`$ with at most two extra columns,
  is needed. In the latter case $`U`$ misses the other child of
  size two, so the same size bound holds.
* At the root a balanced pair uses the already computed transfer
  order. In the [unbalanced case](width-fields.md#the-root), try
  the indicated point comparisons before making the single call on
  an augmentation or projection of $`U`$. If $`U`$ is a pair, its orders
  can instead be enumerated.

The smaller-instance justifications in the two proofs apply to
every call. In particular a projection at equal exterior directions
cannot be needed when that exterior consists of just two labels.
All underlying complete exchanges and their substitutions are lists
of at most $`n`$ steps, so the work at each node outside recursive
calls is polynomial.

Finally count the exchange calls of size at least eight. For a call
of size $`n`$ give it weight $`n-4`$. The sum of the weights of its
children of size at least eight is at most $`n-4`$, by the size
bounds above. Along any branch the size decreases strictly.
Hence the number of such calls is $`O(n^2)`$ by summing weights
over the depths. Smaller calls use constant-size enumerations.
This proves the algorithmic assertion.

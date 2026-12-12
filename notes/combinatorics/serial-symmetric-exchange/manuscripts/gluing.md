# Serial symmetric exchange under gluing

Say a finite matroid satisfies $`G`$ when all its basis pairs satisfy
[Gabow's assertion](../README.md#the-open-problem). Equivalently, keep
each common element fixed and move each element of the symmetric difference
once, always swapping one from each side and preserving both bases. Indeed,
the two labeled copies of a common element must stay on opposite sides, so
can only swap with one another. Omit those steps or append them at the end.

The property passes to minors. For contraction, add the same basis of the
contracted set to both input bases. For restriction, add a fixed extension
of a basis of the restriction to a full basis. This extension works for
every basis of the restriction, since all have the same closure. In either
case the added elements stay fixed. Taking complements of both bases at
every step gives closure under duality.

## Gluing along a tree

At each vertex $`v`$ of a finite tree take a matroid $`M_v`$ satisfying $`G`$.
Its ground set consists of a private set $`E_v`$ and a set $`P_e`$ for each
incident edge $`e`$. All the $`E_v,P_e`$ are pairwise disjoint, with the same
$`P_e`$ used at its two ends. Call $`S\subseteq\bigcup_v E_v`$ feasible if
each $`P_e`$ can be partitioned between its ends so that each vertex receives
a basis of $`M_v`$ on adjoining its assigned elements to $`S\cap E_v`$.

**Theorem.** Suppose some $`S`$ is feasible. At each edge require one of the
following conditions, independently of the conditions at other edges.

1. There is an ordering of $`P_e`$ such that at one end replacing a basis
   element of $`P_e`$ by an absent earlier element always preserves a basis,
   and at the other end replacing by an absent later element always does.
   This includes sets of clones at both ends.
2. At one end the elements of $`P_e`$ are clones, meaning every permutation
   of them fixing all other elements preserves bases. At the other end the
   restriction to $`P_e`$ is round, meaning its ground set cannot be covered
   by two proper flats.

Then the feasible sets form the bases of a matroid satisfying $`G`$.

**Proof.** All feasible sets have size $`\sum_v r(M_v)-\sum_e |P_e|`$.
For two such sets $`A,B`$ choose witnessing local bases. We first arrange
that at each incidence the two assigned subsets of $`P_e`$ are nested.

Under condition 1, replace the assignments for each of $`A,B`$ by a prefix
at the first end and its complementary suffix at the second, preserving
each count. Under condition 2, work at the round end. Remove the assigned
elements of $`P_e`$ from each local basis and build the two completions
together. As long as both sets still need elements, the closure of each
meets $`P_e`$ in a proper flat of the restriction. Indeed each set can be
completed from $`P_e`$, since adjoining all of $`P_e`$ spans and the set is
independent. Roundness allows one more common element. Complete the longer
assignment by augmentation, and use complementary assignments at the
clone end. These operations leave every other edge's assignments unchanged.

For the basis axiom, start with $`a\in A\setminus B`$ and exchange it out of
its local $`A`$-basis towards the local $`B`$-basis. If the replacement is a
private element, we are done. If it belongs to $`P_e`$, it lies in the local
$`A`$-basis only at the opposite end, where we now exchange it out towards
the local $`B`$-basis. Nestedness prevents returning on that edge. The walk
must end in a private element $`b\in B\setminus A`$. The changed assignments
witness feasibility of $`A-a+b`$.

Now choose an exact local exchange path at each vertex for the normalized
basis pair. On an edge $`e`$, the two ends each have exactly $`d_e`$ steps
using $`P_e`$, where $`d_e`$ is the absolute difference of the two assignment
sizes at either end. Nestedness means every such step involves just one
element of $`P_e`$, and all transfers on that edge have a common direction
at one end and the opposite direction at the other.

Join the paths by pairing the first such steps, the second such steps,
and so on. More explicitly, merge across one edge at a time between the
current components of the tree. Interleave the lists preceding the next
paired steps while retaining each local order. Replace those two paired
steps by one swap of their two elements outside $`P_e`$. Interleave the
tails similarly. The two outside elements come from opposite sides and
each moves once. At every resulting state each side still admits a
witness on $`e`$. Its assigned counts at the two ends add to $`|P_e|`$, so
in case 1 use the prefix and suffix again, and in case 2 keep the round
end's actual assignment and use its complement at the clone end. This
changes no other assignment. The merged path retains the order, number
and direction of the steps on each remaining edge, since that edge
touches at most one of the two components. Inductively each component
therefore has a path on its private elements and its still unmerged
incident sets. After the final merge only the private swaps remain.
This proves $`G`$. $`\square`$

With one shared element this synchronization is the usual 2-sum
argument, as in [Bérczi, Mátravölgyi and Schwarcz, Lemma 3.4](https://arxiv.org/pdf/2311.07130v1).
For several shared elements, nested assignments and the freedom to
replace the internal witnesses are the two points that allow local paths
to use different orders.

## Consequences for prescribed block sizes

We need one elementary fact. If $`I,J`$ are equal-size independent sets in
a matroid satisfying $`G`$, they admit an exchange path through
independent sets. Extend them to bases $`I\cup Y,J\cup X`$ of the restriction
to $`I\cup J`$, with $`Y\subseteq J\setminus I`$ and $`X\subseteq I\setminus J`$.
The two added sets have equal size. Use $`G`$ on these bases, keeping their
intersection fixed. At every step omit $`Y`$ on the first side and $`X`$ on
the second. Finally swap $`X`$ against $`Y`$ in any order, since the two
current sets outside $`X\cup Y`$ each extend by all of $`X\cup Y`$.
Thus truncation preserves $`G`$. So does adjoining free elements, by taking
a direct sum with coloops and truncating back to the original rank.
Direct sums preserve $`G`$ by concatenation.

**Corollary.** On disjoint blocks $`E_i`$ take matroids $`N_i`$ satisfying $`G`$.
In each block choose either independence or spanning in $`N_i`$ as the local
condition. Let $`Q`$ satisfy $`G`$ on a copy of the partition, with each block
a set of clones in $`Q`$. Require the counts $`(|S\cap E_i|)_i`$ to occur for
a basis of $`Q`$, in addition to the local conditions on $`S\cap E_i`$. If the
resulting family is nonempty, it is the basis family of a matroid
satisfying $`G`$.

**Proof.** Write $`n_i=|E_i|`$, $`r_i=r(N_i)`$. Use a star with center a minor
of $`Q`$. In an independence block delete $`n_i-r_i`$ copies, leaving $`r_i`$
for the edge. In a spanning block contract $`r_i`$ copies, leaving $`n_i-r_i`$
for the edge. Feasibility and clone symmetry ensure that some basis avoids
all deleted copies and contains all contracted ones. Thus the central
bases encode exactly the allowed counts within the necessary bounds,
subtracting $`r_i`$ in each spanning block.

For an independence block take the leaf $`N_i`$ extended freely by the
$`r_i`$ edge elements. With $`s`$ private elements a local basis uses $`r_i-s`$
edge elements and leaves $`s`$ for the center. For a spanning block extend
$`N_i^*`$ freely by the $`n_i-r_i`$ edge elements, then take the dual. Its
local basis condition is independence of the omitted private elements in $`N_i^*`$,
equivalently spanning of the chosen ones in $`N_i`$. Its rank is $`n_i`$, so
it leaves $`s-r_i`$ edge elements for the center. All edge elements are
clones at both ends. The theorem applies. $`\square`$

For example, with one independent and one spanning block and $`Q`$ uniform
of rank $`r_1+r_2`$ this proves closure under the
[free product of Crapo and Schmitt, Proposition 3.3](https://arxiv.org/pdf/math/0409099v1).

Condition 2 also permits principal extensions into round flats. Take
parallel copies of the elements of the flat as the shared set $`P`$.
Parallel copies preserve $`G`$ by projecting both bases and lifting the
path, exchanging paired copies last. On the other end put the uniform
matroid of rank $`|P|`$ on $`P\cup\{p\}`$. A feasible set using $`p`$ must be
completable after removing $`p`$ by some element of the flat, and this
suffices. This is the
[principal extension criterion of Bonin and Savitsky, Lemma 7.2](https://arxiv.org/pdf/1507.05521v1).
Their Proposition 7.3 treats a different property, $`k`$-base-orderability.
For an arbitrary flat the same transfer works for a pair in which $`p`$
appears only once. Replace that occurrence by a completing old element
of the flat, solve in the old matroid and restore $`p`$ on the corresponding
label. The criterion ensures both bases remain valid. When $`p`$ occurs in
both bases the two old completions may require different elements. That
case for arbitrary flats remains outside the argument.

## A family outside the regular and split classes

For $`k\ge 4`$ truncate the cycle matroid of the prism
$`C_{2k}\mathbin{\square}K_2`$ from rank $`4k-1`$ to $`r=3k`$.
The result satisfies $`G`$ by the
[regular case, Theorem 1.2](https://arxiv.org/pdf/2311.07130v1)
and truncation. Its $`6k`$ elements split into two bases. Take all but one
edge of the top cycle, alternate edges of the bottom cycle and one spoke
at an endpoint of the omitted edge. This is a forest of size $`3k`$, and
so is its complement, since in the complement the sole top edge has a
leaf endpoint.

These examples have no triangles by girth and no triads since deleting
three edges leaves rank at least $`4k-4\ge r`$ before truncation. They are
3-connected. For a partition with both sizes at least two the two ranks
sum to at least $`r+2`$, either because one part spans and the other has
rank at least two or because their ranks are unchanged and sum to at least
$`4k-1`$. Singletons are neither loops nor coloops. There are no nontrivial
tight sets $`S`$ with $`|S|=2r(S)`$. For a proper spanning set the inequality
is strict by size. Otherwise each nontrivial component on $`v`$ vertices has
fewer than $`2(v-1)`$ edges, by simplicity and bipartiteness for $`v\le 4`$
and by the degree bound $`3v/2`$ for $`v\ge5`$.

An old basis restricts to $`U_{3k,4k-1}`$, which has a $`U_{2,4}`$ minor,
excluding binary representability. In a connected split matroid each
four-circuit here would lie in a set with capacity three by
[Bérczi and Schwarcz, Proposition 5 and (H1)](https://arxiv.org/pdf/2203.01779v3).
Indeed a violated capacity must contain the whole circuit by minimality.
Two adjacent squares span rank five, so need different such sets, which
(H1) forbids since $`6-r<0`$.

Finally the restriction to the top cycle, a two-edge bottom path and the
three corresponding spokes has old rank $`2k+2\le r`$. It remains the cycle
matroid of a subdivision of $`K_4`$. Thus these examples are not even
base-orderable. Base-orderability passes to minors by adding common
elements as above, since a bijection allowing every singleton exchange
must fix common elements. For the two spanning trees $`12,23,34`$ and
$`13,14,24`$ of $`K_4`$, both $`12`$ and $`34`$ can exchange only with $`14`$.

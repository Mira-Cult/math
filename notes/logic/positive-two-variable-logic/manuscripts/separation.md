# Positive two-variable separation of regular word languages

This strengthens the order-only decision result in [positive-fragment membership](../README.md#positive-fragment-membership).

**Theorem.** Given finite automata for two languages $`X,Y`$ over $`\Sigma=2^P`$,
one can decide whether there is a predicate-positive $`\mathrm{FO}^2[<]`$
sentence true throughout $`X`$ and false throughout $`Y`$. The predicate set $`P`$
is finite. The words are finite, including the empty word. The only structural
relations are $`<`$ and $`\leq`$. Neither input language needs to be monotone.

For context, ordinary $`\mathrm{FO}^2(<,+1)`$ separation is also decidable
(Place and Zeitoun 2015, [Corollary 5](https://drops.dagstuhl.de/opus/volltexte/2015/4949/pdf/49.pdf#page=7)).
That result allows arbitrary unary predicate signs and adds successor; the
theorem here studies order-only separators with predicate positivity.

Write $`u\preceq v`$ for pointwise label inclusion at equal length and
$`u\equiv_k v`$ for agreement on all ordinary $`\mathrm{FO}^2[<]`$ sentences
of quantifier rank at most $`k`$. We use the following consequence of the
[order-only criterion](order.md#membership-and-separation) for positive separation.
There is **no** positive separator exactly when for every $`k\geq 1`$ there are
words satisfying


```math
x\in X,\qquad y\in Y,\qquad
x\equiv_k u,\qquad u\preceq v,\qquad v\equiv_k y.
\qquad\text{(1)}
```


Indeed, such witnesses defeat any rank-$`k`$ positive separator by monotonicity.
If (1) fails for some $`k`$, take the two unions of $`\equiv_k`$-classes meeting
$`X`$ and $`Y`$, respectively. These are ordinary two-variable languages by
finiteness of the rank-$`k`$ types. No word in the first is below a word in the
second, so the separation lemma applies.

The decision procedure replaces ordinary rank equivalence in (1) by a
relation recognized using a fixed finite control and a common lower bound
on certain repetition counts. We then prove that just one computable lower
bound suffices. The decomposition follows the approach of Place, van Rooijen
and Zeitoun, *Separating regular languages by piecewise testable and
unambiguous languages*, [arXiv:1304.6734v1](https://arxiv.org/abs/1304.6734v1),
Appendix B, Lemmas 7 and 8 and the proof of Proposition 9. Their argument
uses ordinary unambiguous products. We prove the required two-variable
rank estimates and the simultaneous pumping step below.

## Approximating ordinary rank equivalence

For each nonempty subalphabet $`A\subseteq\Sigma`$ fix an enumeration
$`a_1,\ldots,a_m`$, where $`m=|A|`$. For an integer $`q\geq 1`$ define relations
$`H_{q,A}\subseteq A^*\times A^*`$ recursively. Multiplication of relations
here means componentwise concatenation of word pairs. Use $`E^*`$ for all
finite products of elements of $`E`$, and $`E^{\geq q}`$ for the products of
at least $`q`$ elements. Put $`H_{q,\varnothing}=\{(\epsilon,\epsilon)\}`$.
For $`a\in A`$ abbreviate


```math
H_a=H_{q,A\setminus\{a\}},\qquad
B_a=H_a\{(a,a)\},\qquad C_a=\{(a,a)\}H_a.
```


For $`m>0`$ put


```math
\begin{aligned}
H_{q,A}={}&
\left(\bigcup_{a\in A} B_a\right)^*
\left(\bigcup_{a\in A} H_a\right) \\
&{}\cup
(B_{a_1}\cdots B_{a_m})^{\geq q}
(A^*\times A^*)
(C_{a_1}\cdots C_{a_m})^{\geq q}.
\end{aligned}
\qquad\text{(2)}
```


In the second alternative each end has at least $`q`$ consecutive blocks that
each contain every letter of $`A`$. The two middle words are independent.

**Rank estimate.** Set $`f_0(q)=0`$ and
$`f_m(q)=f_{m-1}(q)+2qm+1`$. On words over $`A`$,


```math
\equiv_{f_m(q)}\ \subseteq\ H_{q,A}\ \subseteq\ \equiv_q .
\qquad\text{(3)}
```


All equivalences use the original predicate set $`P`$. An exact letter test in
ordinary logic is a conjunction of the appropriate positive and negated
predicate atoms, with $`x\leq x`$ available for the empty conjunction.

We use three elementary facts about rank equivalence.

* **Splitting at a first or last occurrence.** If $`u\equiv_{r+1}v`$ then
  presence of $`a`$ agrees. If present, cutting each word at its first $`a`$
  gives $`\equiv_r`$-equivalent left factors and $`\equiv_r`$-equivalent right
  factors, excluding the cut letter. With $`a(x)`$ the exact letter test,
  the two domains are given respectively by
  $`\neg a(x)\land\forall y\,(y<x\to\neg a(y))`$ and
  $`\exists y\,(y<x\land a(y))`$. Relativizing each quantifier of a
  rank-$`r`$ sentence to the indicated domain adds at most one to the rank,
  since each guard has rank at most one. The other variable can be bound
  locally inside the guard. Reversing the order gives the last-occurrence
  statement.

* **Concatenation.** If corresponding factors are $`\equiv_r`$-equivalent,
  their concatenations are $`\equiv_r`$-equivalent. For clarity, agreement to
  rank $`t+1`$ of two partial assignments in corresponding factors permits
  a choice of either variable in either factor to be matched in the other,
  keeping the remaining variable if present, with agreement to rank $`t`$.
  Otherwise a conjunction of rank-$`t`$ formulas distinguishing the chosen
  extension from each possible answer, under one existential quantifier,
  contradicts agreement. Use a tautology if there are no answers.
  Keep the variables in corresponding factors and apply this observation
  there at each choice, first forgetting the reassigned variable everywhere.
  Rank-zero atomic tests agree within each factor, and the order between
  different factors is fixed. Induction on formulas gives the conclusion.

* **Changing a middle factor.** Suppose that $`L`$ and $`R`$ are each a product
  of $`q`$ blocks containing every letter of $`A`$, and all words use only $`A`$.
  Then $`LUR\equiv_q LVR`$ for arbitrary $`U,V`$. As in the [cover argument](order.md#a-cover-at-fixed-quantifier-rank),
  give each position its label as type $`T_0`$. Define $`T_{t+1}`$ to consist of $`T_t`$
  at that position and the sets of $`T_t`$ types strictly to its left and
  strictly to its right. Agreement of the global sets of $`T_{q-1}`$ types
  suffices for rank-$`q`$ equivalence. The first choice of a position can
  be matched at type $`T_{q-1}`$. With one variable retained at matching
  type $`T_t`$, a choice of the other to its left, at it, or to its right
  can be matched at type $`T_{t-1}`$ for $`t>0`$. If no variable is retained,
  project the global type sets to the lower rank. Atomic comparisons and
  labels agree at the end, which proves the assertion by formula induction.

  In the two words, for $`0\leq t\leq q-1`$, corresponding positions in
  the first $`t`$ and last $`t`$ blocks have identical $`T_t`$ types. In the
  remaining interval, $`T_t`$ depends only on the letter, by the same rule in
  both words. This holds at zero. For the step to $`t+1`$, each position
  still in the remaining interval sees every previous interior type on
  both sides, because of the two full blocks just removed from the
  interval. It also sees the same outer types in the two words.
  At corresponding positions in the enlarged outer blocks, the unchanged
  portions on either side have matching previous types and any side
  containing the new interior sees all its letter types, since at least
  one full block remains there. This proves the induction. At $`t=q-1`$
  there are still full blocks in the interior, so the two global sets agree.

We prove (3) by induction on $`m`$, with the empty alphabet immediate.
For the left inclusion, start with $`\equiv_{f_m(q)}`$-equivalent words.
Try to cut off $`2q`$ passes through $`a_1,\ldots,a_m`$, always taking the first
occurrence of the requested letter in each remaining suffix. Each successful
cut costs one rank. The two factors before each cut omit the requested
letter, so induction puts their pair in $`H_a`$. If a cut fails, it fails on
both sides and the remaining suffixes likewise belong as a pair to $`H_a`$.
This gives the first alternative of (2). If all passes succeed, retain
only the first $`q`$ passes. In the remaining suffixes, take last occurrences
from the right, in the order $`a_m,\ldots,a_1`$ repeated $`q`$ times. They
exist because each suffix contains $`(a_1\cdots a_m)^q`$ as a subsequence.
Apply the splitting fact afresh to the suffixes after the retained passes.
Together the retained left and right cuts cost $`2qm`$ ranks at most.
The pairs of intervening factors on the right lie in the corresponding
$`H_a`$ by induction. Reading the right part from left to right gives the
$`C`$ factors of (2), while the two central words are unrestricted.

For the right inclusion, induction and concatenation give rank-$`q`$
equivalence of the paired words in the first alternative. In the second,
the left parts are rank-$`q`$ equivalent, as are the right parts. By
concatenation replace both ends by the corresponding ends of the second
word. Now change the middle by the third fact, grouping any extra full
blocks with an adjacent block to leave exactly $`q`$ on each side.
This proves (3).

## One finite graph for all thresholds

For $`q\geq 1`$ let $`W(q)`$ be the existence of


```math
x\in X,\qquad y\in Y,\qquad
(x,u)\in H_{q,\Sigma},\qquad u\preceq v,\qquad
(y,v)\in H_{q,\Sigma}.
\qquad\text{(4)}
```


By (1) and (3), there is no positive separator if and only if $`W(q)`$
holds for every $`q\geq 1`$. In the forward direction use (1) at
$`k=f_{|\Sigma|}(q)`$. In the reverse direction use (4) with $`q=k`$.

Construct a finite directed graph with initial and final vertices, independent
of $`q`$. Its edges carry an idle action or one of three actions $`r_i,t_i,c_i`$
for each of $`s`$ counters. The respective actions start counter $`i`$ at zero,
increase it by one, and finish it with a check that its value is at least
$`q`$. There are no other tests. Finite control records for each counter
whether it is active. A start requires an inactive counter, a tick $`t_i`$
and a finish require an active one, and a finish makes the counter inactive.
All counters are inactive at the initial and final vertices. Thus on any
initial-to-final path, ignoring numerical checks, the projection to the
three actions of each counter has the form $`(r_i t_i^* c_i)^*`$.
The question at threshold $`q`$ is whether some such path passes all checks.

To construct the graph, first read (2) as a finite expression generating
pairs of words by a finite graph with two output tapes. Each edge emits
a letter or $`\epsilon`$ on each tape. A synchronized letter emits $`(a,a)`$,
and $`A^*\times A^*`$ is generated by independent loops emitting $`(a,\epsilon)`$
or $`(\epsilon,a)`$. Disjoint copies of subexpressions with entry and exit
vertices and silent connecting edges implement union, concatenation and
ordinary star. Each occurrence of $`E^{\geq q}`$ in the fully expanded
expression gets a separate counter. Start it on entry, tick once after
each traversal of $`E`$, and finish on exit. A new invocation of this
occurrence can only happen after the earlier one has finished, since
the expression has finite syntax and nested repetitions have distinct
counters. This realizes precisely $`H_{q,\Sigma}`$.

Take two copies with disjoint counters. Track the respective input automata
for $`X`$ and $`Y`$ on the first tapes, allowing their silent moves
independently. Synchronize the second tapes by pairing
edges emitting letters $`a,b`$ there only when $`a\subseteq b`$, allowing
edges silent on the second tape to proceed independently. This enforces
exactly $`u\preceq v`$, since finite runs producing comparable outputs can
always be interleaved up to each successive output letter. Require both
copies to finish and both input automata to accept. Split any edge carrying
multiple actions into a path with fresh intermediate states, one action
per edge, and include the active flags just described. Thus the resulting
graph has a successful path at threshold $`q`$ exactly when $`W(q)`$ holds.

## Pumping all checks at once

**Lemma.** In any graph of the specified kind let $`N`$ be the number of
vertices including active flags, $`d=3s+1`$ the size of the action alphabet,
and $`D=2+N2^s`$. If there is a successful path at threshold $`2D^{3d}`$, there
is one at every positive integer threshold.

**Proof.** The support of a path is the set of actions on it. Every nonempty
path has a decomposition tree of height at most $`3d`$, with single edges at
height zero. Each internal node concatenates two children or concatenates
children all having the same support. Indeed, for current support $`S`$, cut
off shortest consecutive prefixes with support $`S`$ until the remainder
has proper support. Group the full-support pieces in one node. Each is a
proper-support prefix followed by a single edge, so can be split by a
binary node. Use a final binary node to append the remainder. Omit empty
pieces and unnecessary unary nodes. Recursing on proper supports adds at
most three levels per support letter.

Fix a target threshold $`q\geq 1`$. In a subpath, the separators of counter
$`i`$ are its starts and finishes. Its head and tail lengths are the numbers
of $`t_i`$ actions before its first separator and after its last separator.
When there is no separator, both lengths count all its ticks. A complete
interval is a start and its matching finish both inside the subpath,
with length given by the intervening ticks of that counter.

Put $`M_h=2D^h`$. We prove the following assertion at a node of height $`h`$.
Suppose that all complete intervals there have length at least $`M_h`$.
Replace this subpath by a path with the same endpoints and support such that

1. all complete intervals have length at least $`q`$,
2. each head or tail originally of length at least $`M_h`$ has length at least
   $`q`$ after replacement.

The second requirement protects intervals crossing the boundary of a node.
At a leaf, no complete interval exists and all heads and tails have length
at most one, below $`M_0=2`$. Keep the edge unchanged.

At an internal node of height $`h`$, replace each child by induction. This
is applicable since each child's height is at most $`h-1`$, and complete
intervals inside it were complete at the parent. If the arity is at most
$`D`$, concatenate the replacements. A complete interval spanning children
is a child tail, then possibly entire children without separators for this
counter, then a child head. A parent head or tail is also a sum of at most
$`D`$ such pieces. When the length is at least $`M_h`$, some piece has
length at least $`M_{h-1}`$ and is protected by induction. The retained
endpoints, active flags and supports ensure that the pieces still join in
the required way. Complete intervals internal to a single replacement
already have the required lengths.

If the arity exceeds $`D`$, all children have the same support. At the start
of each child record its initial vertex and, for every counter, whether
that child's original head length is at least $`M_{h-1}`$. There are at most
$`N2^s`$ records. Choose child indices $`p<j`$ with identical records.
In the concatenation of replacements, repeat the consecutive children
$`p,\ldots,j-1`$ a total of $`q`$ times. Their endpoints coincide, so this
is a path. The support and outer endpoints are unchanged.

Fix a counter. If its separators are absent in the common support, it has
no complete interval at this node. If any ticks of this counter occur at
all, every child still has a tick, so the repeated part gives at least
$`q`$ ticks. Otherwise the head and tail were zero. If a separator occurs,
every child contains one, so the head and tail come from the first and
last child alone. These are protected whenever required. A complete
interval crossing a child boundary can only span two adjacent children.
At each original such boundary the preceding tail or the following head
had length at least $`M_{h-1}`$, so one of them now has length at least $`q`$.
At a new boundary between children $`j-1`$ and $`p`$, a crossing interval
exists only when the counter is active there. In that case there was a
crossing interval at the original boundary between $`j-1`$ and $`j`$, because
each child has a separator and the active flags agree. If the original tail of
$`j-1`$ had length at least $`M_{h-1}`$, it now has length at least $`q`$.
Otherwise the original head of $`j`$ had length at least $`M_{h-1}`$ and
the matching record gives the same bound for the original head of $`p`$.
By induction its replacement now has length at least $`q`$.
Thus every new complete interval has length at least $`q`$.

At the root, a path passing all checks at threshold $`2D^{3d}`$ satisfies
the hypothesis since the height is at most $`3d`$. Its replacement passes
all checks at threshold $`q`$. The empty path already passes all checks.
This proves the lemma. $`\square`$

## Decision

Construct the graph and test reachability from its initial to its final
vertices with all counters capped at $`2D^{3d}`$, enforcing the checks at
this threshold. This is a finite graph search, since an active counter
only needs values from zero up to the cap. A successful path implies
$`W(q)`$ for every $`q`$ by the lemma, hence there is no positive separator.
Otherwise (4) fails at the tested threshold and a positive separator exists.
In particular the choice $`Y=\Sigma^*\setminus X`$ decides positive
two-variable membership in the order-only signature.

For fixed $`P`$ this decision procedure runs in polynomial time in the sizes
of the two input automata, also for nondeterministic input. Indeed, the
expression (2), $`s`$ and $`d`$ are then fixed. The product construction has
polynomially many states and edges. The cap is polynomial in $`N`$, and
there are only $`s`$ counters, so even the explicit reachability graph has
polynomial size. This estimate concerns the decision problem for two given
automata. It does not bound the size of a separator or the cost of
complementing a nondeterministic automaton.

In fact for each fixed $`P`$, **nonseparability is NL-complete** for
nondeterministic finite automata given by explicit finite transition tables,
under deterministic logarithmic-space many-one reductions. The graph
vertices consist of a constant amount of control information and a fixed
number of state indices and counters of polynomial magnitude. They take
logarithmic space, as do edge tests by scanning the input tables. An
upper bound on the cap can replace the cap, since success at a higher
threshold implies success at the cap. Thus a nondeterministic machine
can guess a successful path with a logarithmic-space length counter,
stopping after a polynomial bound on the number of vertices.

For the converse, encode a directed reachability instance by taking one
state per vertex, source initial, target final, and giving every edge
the same letter, say $`\varnothing\in 2^P`$. Let $`X`$ be this automaton's
language and $`Y=\Sigma^*`$. There is no separator exactly when $`X`$ is
nonempty. Reachability itself encodes any nondeterministic logarithmic-space
computation by the polynomial-size graph of configurations, with edges
enumerable in logarithmic space and a common target added for accepting
configurations. This proves hardness even for a one-letter alphabet.

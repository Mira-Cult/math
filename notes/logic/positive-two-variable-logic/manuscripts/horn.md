# Simultaneous positive definitions subject to Horn implications

For [positive-fragment membership](../README.md#positive-fragment-membership) fix a finite predicate set
$`P`$ and let $`\Sigma=2^P`$. For $`r\ge0`$, let $`\mathcal C_r`$ consist of
the languages defined by a predicate-positive two-variable order-only
sentence on [padded windows](successor-membership.md#window-encoding)
$`D_r(w)`$. For $`r=0`$ use the original letters. Window bits and the
inside and outside flags at each offset are unary predicates. All
tests include the empty word in their domain. The union over $`r`$ is
the positive two-variable fragment with order, successor and their
structural complements.

The finite-cover viewpoint is part of the general Covering Problem of
Place and Zeitoun, which includes an algorithm for ordinary FO² covering
([MFCS 2016, §2, §5.3, Theorem 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol058-mfcs2016/LIPIcs.MFCS.2016.77/LIPIcs.MFCS.2016.77.pdf)). The systems below instead constrain
the unknown definitions to predicate-positive FO² on fixed-radius
successor windows.

**Theorem.** Given $`r`$ and finitely many unknown languages
$`K_1,\ldots,K_s`$, it is decidable whether there are simultaneous
definitions in $`\mathcal C_r`$ satisfying any finite list of rules

```math
E\cap\bigcap_{i\in I}K_i\subseteq K_j .            \tag{1}
```

Each $`E`$ is a given regular language, $`I\subseteq\{1,\ldots,s\}`$
may be empty, and the conclusion may instead be $`\varnothing`$.
One can construct definitions in the positive case. The result
also holds for systems obtained by replacing **every** $`K_i`$ by
its complement in (1).

Taking one unknown gives [order-only separation](separation.md) at
$`r=0`$. A further consequence is **covering**. Given regular
$`L,Y_1,\ldots,Y_t`$, one can decide whether $`L`$ admits a finite cover
by members of $`\mathcal C_r`$, each avoiding at least one $`Y_i`$.
Take the union $`K_i`$ of those members avoiding $`Y_i`$, using
$`\varnothing`$ for an empty list. The conditions are
$`Y_i\subseteq K_i^c`$ and $`L\cap\bigcap_i K_i^c=\varnothing`$.
Conversely any such $`K_i`$ form the required cover.
For fixed $`P,r`$ and a fixed finite pattern of rules, failure of
the system is in NL for explicitly presented nondeterministic
automata for the guards. For order-only separation this upper
bound is [sharp](separation.md#decision).

## Small trees of implications

Write $`u\sqsubseteq_k v`$ if all positive two-variable order-only
sentences of rank at most $`k`$ true on $`D_r(u)`$ hold on $`D_r(v)`$.
This is a preorder with finitely many equivalence classes by finiteness
of ordinary rank types. Every upward set for this preorder has a
positive definition. For each included class and each excluded one
there is a sentence true on the former and false on the latter.
Take the conjunction for each included class, then their disjunction,
allowing the two truth constants. In the complemented case use the
reverse preorder, whose upward sets are exactly complements of
upward sets for the original preorder.

Fix $`k\ge1`$. In either orientation start with all unknown sets empty.
Whenever (1) applies at $`u`$, put $`u`$ and its entire upward closure
into the indicated set. For the complemented case these are the
sets representing $`K_i^c`$. Report failure if a rule with empty
conclusion applies. This is least closure on finitely many classes.
Failure is forced in every solution upward for this fixed $`k`$,
by induction. Otherwise the resulting sets solve all rules.

Failure at $`k`$ is equivalent to existence of a finite rooted tree.
At each node choose a rule and a word in its guard. The root has
empty conclusion. A node with premises indexed by $`I`$ has one child
for each $`i\in I`$, using a rule with conclusion indexed by $`i`$.
Require the child's word to be below the parent's in the chosen
preorder. The tree records precisely a derivation of failure.
In a smallest such tree no index can occur twice as conclusion on
one branch. The subtree of the lower occurrence could replace that
of the higher, by transitivity. Thus there are at most $`s`$ edges
on each branch, leaving finitely many rule trees independent of $`k`$.

A definable solution exists exactly when closure succeeds for some
$`k`$. In one direction take a common rank for the solution sentences.
In the other use definability of upward sets.

## Checking all ranks

Use the full alphabet $`\Gamma`$ of bit sets of the window predicates,
allowing formal labels. On actual words put $`u R_q v`$ if there exist
formal words $`a,b`$ with

```math
(D_r(u),a)\in H_{q,\Gamma},\qquad a\preceq b,\qquad
       (D_r(v),b)\in H_{q,\Gamma},
```

where $`\preceq`$ compares bits at equal length. Use the
[rank bounds on $`H`$](separation.md#approximating-ordinary-rank-equivalence).
Then

```math
\sqsubseteq_{k(q)}\ \subseteq\ R_q\
                            \subseteq\ \sqsubseteq_q              \tag{2}
```

for some $`k(q)\ge1`$. The right inclusion follows from ordinary
rank-$`q`$ equivalence at both ends and positivity in the middle.
For the left inclusion consider the finitely many ordinary
rank-$`f_{|\Gamma|}(q)`$ classes of formal words. For each ordered
pair of classes with no comparable representatives in that order,
[product separation](order.md#membership-and-separation) supplies
a positive separator of the two classes. Choose $`k(q)`$ at least
all their ranks. If $`u\sqsubseteq_{k(q)}v`$, the classes containing
the two encodings must therefore admit $`a\preceq b`$, proving the
inclusion. In the complemented case reverse the relations in (2).
No bound on $`k(q)`$ is used by the decision algorithm.

By (2), absence of a solution is equivalent to existence, for every
$`q\ge1`$, of some rule tree of the bounded size above with its edges
tested by $`R_q`$ in the appropriate direction. We now construct one
finite graph for this test. At each node use an automaton for the
window encoding of its guard. At each edge use the
[two-tape graph](separation.md#one-finite-graph-for-all-thresholds)
for $`R_q`$ on the two encodings, retaining the two tapes for the actual
words and hiding the comparable pair. All copies use disjoint counters.

For clarity, compose up the tree. Each subtree gives a graph with a
single visible output, its root's encoded word. Attach such a graph to
the child tape of an edge by synchronizing those letters. The combined
graph now exposes only the parent tape. Intersect all graphs from the
children with the parent's guard automaton by synchronizing the common
parent word. At each synchronization allow independent moves silent
on the shared tape. This works exactly because any finite list of runs
with equal shared output can be interleaved up to each successive
output letter, including all initial and trailing silent moves. No
additional tape of a merged subtree needs to be matched later.
Thus every intended word assignment yields a run, and conversely
projection recovers witnesses for every edge using the same word
at each node.

Take the union over all rule trees and hide the final tape.
Split multiple actions into paths with fresh intermediate states.
Counters still perform only start, tick and finish actions in the
required order with finite active flags. The
[simultaneous pumping lemma](separation.md#pumping-all-checks-at-once)
decides whether the resulting graph accepts at every threshold by
testing a single computable threshold. If a solution exists, one
can find the sentences by enumeration and regular inclusion tests.

For fixed parameters each tree has constant size, each window
transducer has fixed size and the number of counters is constant.
The graph is polynomial in the input size. The lemma's cap is
polynomial too, since the action alphabet is fixed. Vertices and
actions of the products, with capped counters, can be tested in
logarithmic space as in the [two-language argument](separation.md#decision).
Guessing a path up to the number of configurations proves the NL
upper bound. $`\square`$

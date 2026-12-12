# Taylor templates and the two deletion procedures

The positive answer to [Taylor-template question](../README.md#question) follows from
[Peng–Wu, Theorem 1.1](../references.md#pw26) and
[Barto–Kozik, Theorem 4.1](../references.md#bk12).
Here we check the implication, including the exact algorithm used in
[CGP26 §2.6](../references.md#sources). The existence theorem for weak
near-unanimity templates is an external preprint result.

## Stable families

Fix an input $`A`$, template $`T`$ and width $`k\ge 1`$. Write $`U`$ for a subset
of the universe of $`A`$ of size at most $`k`$, including the empty set.
A **stable family** in the sense of PW26, Definition 2.1 consists of
nonempty sets $`S(U)`$ of legal maps $`A[U]\to T`$ with the following properties.

1. Restriction maps $`S(U)\to S(V)`$ are well defined and onto whenever
   $`V\subseteq U`$.
2. For each $`P`$ and each $`s\in S(P)`$ separately there are integer tables
   $`\lambda_U`$ on all $`S(U)`$ such that $`\lambda_P=\delta_s`$ and

```math
\lambda_V(t)=\sum_{u\in S(U),\ u|_V=t}\lambda_U(u)
   \qquad(V\subseteq U,\ t\in S(V)).
```


In particular every table sums to one by restriction to the empty set.
The entries may have either sign. A nullary atom is already tested at
the empty set.

CGP26 §2.1, footnote 3 excludes repeated variables within input tuples.
The problem here allows arbitrary finite structures. For each relation
symbol and each equality pattern of its argument positions, introduce a
symbol with one argument per block, ordered by first occurrence. Collapse
each input tuple according to its pattern. Interpret the new symbol on
$`T`$ by pulling the old relation back along coordinate repetition. Distinct
blocks can take the same template value. All partial homomorphism sets on
all contexts and all restriction maps are unchanged, since testing the
collapsed tuple reads exactly the original variables with the original
multiplicities. Every polymorphism still preserves these relations by
coordinatewise application. The recoded signature is finite and depends
only on the old one.

**Fixed point.** The [algorithm defined here](../README.md#model)
accepts if and only if a stable family exists.

Indeed, an accepting terminal collection has the restriction and extension
properties by maximal consistency pruning. The separate tests in its last
integer step supply the pinned tables by CGP26 (4a)–(4b). Conversely,
suppose a current collection contains a stable family $`S`$. Ordinary
consistency pruning retains $`S`$, since $`S`$ is itself consistent and unions
of consistent collections are consistent. For each pin in $`S`$ extend its
own tables by zero on all extra maps of the pruned collection. The marginal
equation for an extra map has both sides zero, since no map in $`S`$ restricts
to it. For a map in $`S`$ the extra summands are zero. Thus the integer step
also retains $`S`$, including the required zeros on the pin's competitors.
Induction from the full collection of legal maps proves survival to
stabilization. Finiteness ensures stabilization.

This argument compares acceptance at the fixed point. It does not require
different deletion procedures to have identical intermediate collections.
By PW26, Proposition 2.2, the same stable families characterize acceptance
in their formulation.

## From Taylor to weak near-unanimity

Suppose $`|T|\ge 2`$ and $`f`$ is a Taylor polymorphism as in
[the model](../README.md#model). The one-operation algebra
$`(T,f)`$ generates an idempotent Taylor variety, since the given identities
hold throughout the generated variety. For any prime $`p>|T|`$, BK12,
Theorem 4.1 gives a cyclic $`p`$-ary term. It preserves every template relation
by composition and is idempotent. Moving a single exceptional argument
by cyclic shifts gives equal outputs at all positions, exactly the weak
near-unanimity identities.

PW26, Theorem 1.1 now gives a width $`k(T)`$ for the given finite signature,
chosen before the arbitrary finite input $`A`$. By the fixed-point argument
above, acceptance at this width implies $`A\to T`$. In the other direction
a homomorphism gives a stable family at every width by taking singleton
restrictions and their point masses.

If $`|T|\le 1`$, take the maximum of one and all signature arities. A
nonempty input cannot map to an empty template and already fails at a
singleton context. In the remaining cases there is a unique candidate
map, and any violation is visible on its scope. This includes the empty
input and all nullary constraints.

# Simultaneous definitions in nested fragments

The [mutual comparison theorem](mutual.md) also extends the
[Horn criterion](horn.md) for [positive-fragment membership](../README.md#positive-fragment-membership).
Let $`\mathcal C_r`$ be the predicate-positive two-variable
order-only fragment on [windows](successor-membership.md#window-encoding)
of radius $`r`$, let $`\mathcal B_r`$ be its Boolean closure and let
$`\mathcal O_r`$ be the full ordinary two-variable order-only
fragment on those windows. Radius zero uses the original letters.

## Boolean constraints

Given finitely many unknown languages required to belong to
$`\mathcal B_r`$, one can decide simultaneous satisfaction of
arbitrary pointwise Boolean constraints with regular guards.
Such a constraint requires that at each word in a specified
regular set, the truth vector of the unknown memberships
satisfy a prescribed Boolean formula. Definitions can be
constructed if they exist.

Indeed, for each possible truth vector $`a`$ let $`E_a`$ be the
union of all guards whose formulas forbid $`a`$. At rank $`k`$
the permitted unknowns are arbitrary unions of the classes
for mutual positive comparison $`\sim_k`$ on windows. Every
such union is definable by Boolean operations on the finitely
many positive sentence truth values. Thus failure at rank
$`k`$ means some class meets every $`E_a`$. Choices at different
classes are independent. Failure at every rank is exactly
the all-ranks graph test for one vertex per $`E_a`$, with all
vertices mutually reachable. Use the mutual comparison theorem.
A successful system can be solved by enumerating possible
definitions and checking the regular constraints.

In particular this decides covering by members of $`\mathcal B_r`$.
For regular $`L,Y_1,\ldots,Y_t`$ ask for
$`L\subseteq\bigcup_i K_i`$ with $`Y_i\cap K_i=\varnothing`$.
A finite cover in which each piece avoids at least one $`Y_i`$
gives these $`K_i`$ by finite unions, and conversely.

## Mixed Horn constraints

In the Horn criterion each unknown $`K_i`$ may now be assigned
**independently** to $`\mathcal C_r`$, $`\mathcal B_r`$ or
$`\mathcal O_r`$. At rank $`k`$ use its assigned preorder,
respectively positive preservation $`\sqsubseteq_k`$, mutual
positive comparison $`\sim_k`$ or ordinary equivalence
$`\equiv_k`$. Upward sets for each are exactly the corresponding
rank-bounded languages. For Boolean closure, rank-bounded means
using Boolean combinations of positive sentences through that rank.

Form a least closure as in the
[rule trees](horn.md#small-trees-of-implications), propagating
each conclusion according to its own preorder. In a smallest
failure tree no conclusion assigned $`\mathcal C_r`$ repeats
on a branch. Indeed every preorder in use implies
$`\sqsubseteq_k`$, so the subtree of the lower occurrence could
replace the higher one. Within a branch segment free of these
conclusions, no conclusion assigned $`\mathcal B_r`$ repeats
by the same argument with $`\sim_k`$. Finally within a segment
free of both kinds, no remaining conclusion repeats. Thus if
the three counts of unknowns are $`p,b,o`$, there are at most
$`(p+1)(b+1)(o+1)-1`$ edges on each branch.

There are now finitely many rule trees to check. At edges
assigned $`\mathcal C_r`$ use the two-tape test $`R_q`$ of the
[Horn algorithm](horn.md#checking-all-ranks), at those assigned
$`\mathcal B_r`$ use $`J_q`$ of the mutual comparison theorem,
and at those assigned $`\mathcal O_r`$ use the
[ordinary approximation](separation.md#approximating-ordinary-rank-equivalence)
$`H_{q,\Gamma}`$ for the window alphabet. All three tests imply
their target relations at rank $`q`$ and follow from sufficiently
high rank. Hence the same tree composition and pumping algorithm
decides failure at every rank. This also works reversing all the
positive preorders, to allow complements of positive languages
in place of positive languages.

More generally the pruning argument works for any finite chain
of assigned preorders ordered by inclusion, each admitting a
two-tape approximation of this kind. If they have multiplicities
$`m_1,\ldots,m_d`$ from largest to smallest, the bound is
$`\prod_i(m_i+1)-1`$. In particular one can vary the radii within
any one of the three fragments, since comparisons at larger
radii imply those at smaller radii. To synchronize a vertex
word across different radii, use its largest window encoding
and project each letter to the required radius.

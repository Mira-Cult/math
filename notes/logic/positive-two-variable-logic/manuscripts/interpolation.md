# Interpolation with prescribed predicate polarities

The [separation lemma](order.md#separating-two-products) for
[order-only preservation](../README.md#order-only-preservation) yields a Lyndon interpolation statement
for **sentences over finite words**. All signatures here have only unary
predicates and the structural comparisons $`<,\le`$. We allow the empty word.

There is separate work on FO² interpolation over arbitrary relational
structures. Jung and Wolter show that FO²-interpolant existence is
decidable even though FO² lacks Craig interpolation ([2021, Theorem 1](https://www.informatik.uni-bremen.de/tdki/research/papers/2021/JW21.pdf)).
For extensions of FO² that satisfy Craig interpolation, ten Cate and Comer
show that FO is expressible already in any strong extension with that
property ([2025, §3, Theorem 3.2](https://lmcs.episciences.org/16436/pdf)). These structure-general results do not state
the finite-word result below, which also prescribes the signs of shared
unary predicates.

**Theorem.** Suppose $`\varphi\Rightarrow\psi`$ holds on all words over
the union of the two predicate vocabularies. Suppose each of $`\varphi`$
and $`\neg\psi`$ is either an ordinary two-variable sentence or a prenex
$`\exists^*\forall^*`$ sentence with any number of variables. Then there is
a two-variable sentence $`\eta`$ with


```math
\varphi\Rightarrow\eta\Rightarrow\psi
```


on all these words. In negation normal form, each signed unary literal in
$`\eta`$ occurs with the same sign in both $`\varphi`$ and $`\psi`$. In particular
this holds for an implication between two ordinary two-variable sentences,
or from a $`\Sigma_2`$ sentence to a $`\Pi_2`$ sentence.

## Products for existential-universal sentences

The [marked cover](order.md#a-cover-at-fixed-quantifier-rank) handles
two variables. Here is the other cover we need.

Take a model of $`\exists^e\forall^d\,\chi`$ with quantifier-free $`\chi`$.
Mark the positions of chosen existential witnesses, retaining their
equalities and order. In each gap perform $`d`$ rounds of marking the first
occurrence of each letter present in every remaining gap. Form the product
of all the marks in order, with an arbitrary word on the original letters
of each final gap allowed in that gap.

In each original witness gap, **every scattered subword of length at
most $`d`$** of a replacement is a scattered subword of the original gap.
Induct on $`d`$, with the empty subword immediate. Realize the first selected
letter at its first occurrence, a mark from the first round. It is at or
before the selected occurrence in the order of that round's pieces.
What remains of the selection lies after this mark. Within each following
first-round gap the selected part has length at most $`d-1`$, so it can
be embedded by induction. Keep any intervening selected marks. This gives
the required embedding of the whole subword.

Consequently every choice of the universal tuple in a replacement word
can be matched in the model. Keep the witness marks and use the embeddings
for the ordered distinct positions of the tuple in each witness gap.
Assign repeated variables to the same position. Every atom has identical
truth value, so $`\chi`$ holds. Thus the whole product satisfies the sentence.

There are at most $`(e+1)\binom{d+s}{s}-1`$ marks on an alphabet of size
$`s`$. Indeed after one round inside a gap, its $`j`$-th subgap numbered
from zero uses at most $`j`$ letters, since their first occurrences precede
it. For $`d\ge1`$ induction bounds the resulting number of gaps per original
gap by $`\sum_{j=0}^s\binom{d-1+j}{j}=\binom{d+s}{s}`$, with one gap for
$`d=0`$. Hence finitely many products cover the language exactly.

## Keeping only common signed literals

Put both $`\varphi`$ and $`\psi`$ in negation normal form. Let $`C`$ consist
of the signed unary literals common to them, treating a predicate and its
negation as separate symbols. Project a letter to the subset of $`C`$ true
at that letter. Under this letter map a product is again a product, by
mapping marks and gap alphabets directly. Thus the projected languages of
$`\varphi`$ and $`\neg\psi`$ are finite unions of products over $`2^C`$.

No projected word of the first language is below a projected word of
the second. Otherwise take original words $`u\models\varphi`$ and
$`v\models\neg\psi`$ with comparable projections in that order. At each
position keep all true signed unary literals from $`\varphi`$ on $`u`$ and
all true ones from $`\neg\psi`$ on $`v`$. A conflict would require a literal
of $`\varphi`$ true on $`u`$ whose opposite occurs in $`\neg\psi`$ and is true
on $`v`$. That literal is in $`C`$ and false on $`v`$, contrary to the comparison.
So a single word can satisfy all the requirements, assigning unused bits
arbitrarily. The two original words have the same length. Structural atoms
therefore agree on corresponding assignments. Induction on the negation
normal forms makes the new word satisfy both $`\varphi`$ and $`\neg\psi`$,
contradicting the hypothesis.

Take a positive two-variable separator over $`C`$ and replace each new
predicate by the signed literal it denotes. This is the required $`\eta`$.
The separator is defined on the full alphabet $`2^C`$, even though actual
projections need not realize every letter. This causes no restriction
on substitution.

## Why the direction matters

An implication between two $`\Sigma_2`$ sentences need not have any such
two-variable interpolant. Use the same sentence on both sides, asserting
that two positions carrying $`p`$ are adjacent. With three variables this is


```math
\exists x\exists y\forall z\,
(x\lt y\land p(x)\land p(y)\land (z\le x\lor y\le z)).
```


Writing $`0,1`$ for absence and presence of $`p`$, compare
$`(01)^{q+1}1(01)^{q+1}`$ with $`(01)^{2q+2}`$ for $`q\ge1`$.
Only the first satisfies the sentence. In the second, each of the $`q`$
rounds of the first-and-last cover removes exactly one copy of $`01`$ at
each end of the remaining central gap. That gap still contains both
letters. Inserting the extra $`1`$ there preserves rank-$`q`$ two-variable
agreement by the cover argument. An interpolant would have to define
the sentence, which is impossible.

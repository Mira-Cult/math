# Complexity of two-variable membership with order alone

This treats [positive-fragment membership](../README.md#positive-fragment-membership) with order alone.
It also gives the case of no unary predicates in both signatures.

**Theorem.** For every fixed nonempty finite predicate set, positive
two-variable membership is NL-complete on explicit deterministic
automata and PSPACE-complete on explicit nondeterministic automata.
This holds even under a monotonicity promise, or under an ordinary
two-variable definability promise, separately. Ordinary two-variable
membership has the same complexities, even under monotonicity.
We use deterministic logarithmic-space many-one reductions for NL
and polynomial-time many-one reductions for PSPACE.

The promise of both monotonicity and ordinary definability together
already guarantees a positive definition by [preservation](order.md).
With successor, [hardness holds even under both promises](successor-complexity.md).

## Upper bounds

For fixed predicates one can use the [NL algorithm for order-only
nonseparability](separation.md#decision) on a deterministic automaton
and its complement. Positive membership means precisely separability
in this instance. For ordinary membership encode each letter as its
own singleton in a new fixed predicate set on both automata. On these
codes an ordinary formula becomes positive after pushing negations
to atoms and replacing each letter condition by the disjunction of
its allowed singletons. Conversely the new singleton predicates pull
back to exact letters in ordinary logic. Only the coded words enter
the two separator requirements.

Complementation in NL and simulation on subsets give the desired
space bounds as in [successor membership](successor-complexity.md#space-bounds).
The upper bounds also hold for varying predicate sets and explicit
alphabets. Let $`n`$ be the number of deterministic states. For this use the [ordinary test and monotonicity](order.md#membership-and-separation).
The ordinary identity in [PS16, v1, p. 2](../references.md#sources) is

```math
(st)^\omega t(st)^\omega=(st)^\omega .
```

Use the [three runs](successor-complexity.md#comparison-with-the-ordinary-algebraic-criterion)
with all $`e`$ factors omitted. Indeed $`(st)^{n!}`$ has form $`s't`$
with $`s'`$ nonempty, and failure is equivalent to the three runs
there for $`Z=s't`$ with nonempty $`s',t`$. This gives the ordinary
NL test directly. A separate reachability test with comparable
letters checks monotonicity.

## Hardness under an ordinary promise

Use the [finite exceptions](successor-complexity.md#finite-exceptions)
$`H\subseteq\{0,1\}^*`$ of the appropriate reduction. We have an
automaton accepting the complement of $`H`$ and seek to decide
$`H=\varnothing`$. Reject exactly the binary words $`1w`$ for $`w\in H`$,
using one additional initial choice of action on the first bit.
This cofinite language is ordinary two-variable definable. Exact
lengths and individual positions at a specified distance from
the beginning are testable by counting predecessors with nested
order quantifiers, using two variable names. If $`H`$ is empty the
language is universal. Otherwise some $`0w`$ is accepted with $`1w`$
rejected. Thus positive membership answers the original question.

## Hardness under monotonicity

We need slightly more information from the finite-exception
construction. Use a fixed finite alphabet $`A`$, allowing a larger
one for the machine tape. In addition to $`H`$ use a finite
prefix-closed $`J\subseteq A^*`$ containing $`H`$ and the empty word.
Both **complements** have small automata.

* For the deterministic reduction $`H`$ consists of binary choice
  strings of length $`N`$ giving accepting paths. Take $`J`$ to be all
  binary strings of lengths at most $`N`$.
* For the nondeterministic reduction use the original row symbols
  and row separator before encoding them into bits. Take $`J`$ to
  consist of all prefixes of the unique complete history of the
  deterministic polynomial-space decider, whether accepting or
  rejecting. It is finite since the machine halts. The set $`H`$
  contains just that complete history if accepting and is empty
  if rejecting.

In the second case the complement of $`J`$ is recognized by a
polynomial-size nondeterministic automaton. Require consistent
column positions for symbols and separators, and agreement with
the initial row wherever present. After a complete halting row
any further symbol is an error. Each cell in a later row, even
an incomplete one, must agree with the prediction from the
previous complete row. Check an error by guessing the row and
column, reading the triple in the preceding row and comparing
at the predicted column as in the
[history check](successor-complexity.md#finite-exceptions).
All checks concern only symbols already present. If no error
occurs, induction on the rows gives a genuine prefix, allowing
a final separator after a nonhalting row. The column counter,
the chosen column and finite control suffice.

### A monotone binary parser

Take a block of $`|A|+1`$ bits, with a slot for each data symbol
and one for a delimiter. A data block has a single one in the
indicated data slot. Read the maximal prefix of consecutive
data blocks, spelling a word $`w`$. Use the first applicable rule.

1. Accept if $`w\notin J`$.
2. If no full block follows, or the next block is all zero,
   reject.
3. If the next block has at least two ones, accept.
4. Otherwise the next block has just the delimiter bit set.
   Accept if $`w\notin H`$ or if the number of remaining bits
   after this block is even.

Both complement automata can be run on the data prefix with
fixed control for blocks and the remaining rules. For a
nondeterministic input take the union of the branches for the
two complement checks and the direct acceptance conditions.
This preserves the size and reduction bounds.

The parser is monotone. An increase inside a data block at
the earliest such change forces acceptance by the block with
at least two ones. If the data prefix remains intact and
$`w\notin J`$, any extension of that prefix still spells a word
outside $`J`$. In the remaining accepting cases a block with
several ones stays so, or a delimiter stays unchanged or gains
an extra one. The suffix length does not change.

If $`H`$ is empty the outcome is determined by the first

```math
(|A|+1)(1+\max\{|w|:w\in J\})
```

bits, or by the whole word if shorter. Indeed, by then a
block outside the data code has settled the outcome, or the
prefix is too long to lie in $`J`$. This is ordinary two-variable definable
by fixed position and length tests, hence positive by
preservation.

If $`w\in H`$, fix its data blocks followed by the delimiter
block. On constant zero tails the outcome alternates forever.
The [middle-factor lemma](separation.md#approximating-ordinary-rank-equivalence)
on the one-letter tails precludes any ordinary definition.
Thus the monotone reduction gives hardness for ordinary and
positive membership simultaneously. As before, any extra
predicates can be ignored and set to false in definitions.
This proves the theorem. $`\square`$

## No unary predicates

With a one-letter alphabet, ordinary and positive two-variable
definability, with or without successor, coincide with being
finite or cofinite. The constant interiors of sufficiently long
words, or of their padded windows at any fixed radius, agree
to each fixed order-only rank by the middle-factor lemma and
concatenation. Every fixed length is positively testable by
structural comparisons alone. This also characterizes unary
piecewise testability since a scattered subword condition is
just a length threshold. Hence all four membership tests are
L-complete for deterministic automata and coNP-complete for
nondeterministic automata by [Masopust and Krötzsch, Theorems
5.2 and 5.3](../references.md#sources).

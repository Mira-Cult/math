# Separation when the unclassified words form a bounded language

For the successor variant of [positive-fragment membership](../README.md#positive-fragment-membership), write
$`\mathcal C`$ for the languages defined by predicate-positive
two-variable sentences with order, successor and their structural
complements. The alphabet is $`\Sigma=2^P`$ with $`P`$ finite. Separation
of $`X`$ from $`Y`$ asks for a member of $`\mathcal C`$ containing $`X`$
and disjoint from $`Y`$.

**Theorem.** Given two regular languages $`X,Y`$, separation is decidable
if the language $`W=\Sigma^*\setminus(X\cup Y)`$ is bounded, meaning
$`W\subseteq w_1^*\cdots w_t^*`$ for fixed nonempty words $`w_i`$.
The same holds after taking the upward closure of $`X`$ and the downward
closure of $`Y`$ if that makes the remaining language bounded.
In the positive case one can construct a separator.

The closures are regular by guessing the original letter at each
position. They preserve the separation question by monotonicity.
Reject any intersection. Under the boundedness promise a list of words
can be found by enumeration and regular containment.

Both inputs can have exponential growth. For instance on $`\{0,1\}`$ let
$`X`$ consist of all words beginning with $`1`$ and those beginning with $`01`$
followed by a suffix with at least three ones. Let $`Y`$ consist of words
beginning with $`00`$ and those beginning with $`01`$ followed by a suffix
with at most one one. The remaining words, apart from lengths below two,
lie in $`01\,0^*1\,0^*1\,0^*`$.

We use [decidable membership](successor-membership.md) and the proof of
[separation with one bounded input](bounded-separation.md).
The general [two-input problem](undecidable-separation.md) is undecidable.

## Covering the unclassified words

Suppose we have two languages $`A,B\in\mathcal C`$ with

```math
A\cap Y=\varnothing,\qquad X\subseteq B,
                 \qquad W\cap B\subseteq A .
                 \tag{1}
```

Then separation is equivalent to membership of

```math
A\cup(B\cap X)
                 \tag{2}
```

in $`\mathcal C`$. Indeed (2) separates the inputs as sets.
If $`S\in\mathcal C`$ separates, then (2) equals $`A\cup(B\cap S)`$.
The expressions agree on $`X\cup Y`$, and any extra point of $`B\cap S`$
outside those inputs is already in $`A`$ by (1). Now use closure of
$`\mathcal C`$ under union and intersection.

It therefore suffices to cover $`W`$ by finitely many pieces, each of
which can either be separated from $`Y`$ or avoided by a member of
$`\mathcal C`$ containing $`X`$. Take for $`A`$ the union of the separators
of the first kind and for $`B`$ the intersection of those of the second
kind. Empty lists give $`\varnothing,\Sigma^*`$ respectively. The pieces
may overlap and extend outside $`W`$.

Consider expressions with a fixed finite sequence of factors. A factor
is either a fixed word or $`v_i^{n_i}`$ for a fixed nonempty $`v_i`$ and
its own variable $`n_i\ge0`$. For $`N\ge1`$ let $`U_N`$ be the language
of the expression with every variable at least $`N`$.

**Stabilization.** Every sentence in the logic is eventually constant
on these words as all variable exponents grow. More precisely, for
some $`N`$ it either accepts all of $`U_N`$ or rejects all of $`U_N`$.

To see this, use the [translation to windows](successor-membership.md#window-encoding)
at some radius $`r`$ and ordinary order-only rank $`m`$. In each variable
factor leave a fixed positive number of whole copies at both ends,
enough for at least $`2r+1`$ letters per end. For large exponents all
windows centered outside the remaining middles form the same intervening
words independently of the exponents. Within a middle the window word
is a power of a fixed word of periodic windows. Once there are at least
$`2m`$ copies these powers are equivalent at rank $`m`$ by the
[middle-factor lemma](separation.md#approximating-ordinary-rank-equivalence),
using $`m`$ full copies on each side. Concatenation proves the assertion.

Here is the recursive algorithm, starting with $`w_1^{n_1}\cdots w_t^{n_t}`$.
For the current expression decide the two questions

```math
\begin{array}{ll}
 \text{(a)} &\text{Can some } U_N\text{ be separated from }Y?\\
 \text{(b)} &\text{Can }X\text{ be separated from some }U_N?
 \end{array}
 \tag{3}
```

We give these decisions below. If both answers are negative, **no**
separator for $`X,Y`$ exists, since any such sentence would answer one
question positively by stabilization. Otherwise take one affirmative
answer and find an $`N`$ and a witnessing sentence by enumeration.
The checks are regular containments. This covers $`U_N`$ by a piece
of the required kind.

To cover what remains, for each variable and each value $`0,\ldots,N-1`$
recurse with that variable fixed at that value. Every tuple missed by
the tail is included. A constant expression has no further calls.
The number of variables decreases strictly, so this terminates.
If no negative certificate arose, apply the membership test to (2).
In particular, the membership test checks that all the decisions on
the pieces can be combined with the input constraints.

## A radius independent of the minimum exponents

For (3b) interchange the languages, complementing every letter bit.
Complementing truth as well and pushing negations to atoms preserves
the logic and positivity. The expression keeps its form, so we treat
only (3a).

We claim that one computable radius $`R`$ works for **all** $`N`$.
That is, $`U_N,Y`$ admit a separator if and only if $`D_R(U_N),D_R(Y)`$
admit a positive order-only two-variable separator. One implication
uses the window translation. For the other we adapt the proof for
[one bounded input](bounded-separation.md). With no variables, the
ordinary bounded-input result already decides (3a), so assume there is
at least one.

Remove empty constant factors. Write $`s`$ for the number of surviving
factors, and $`u_1,\ldots,u_s`$ for their words, taking the whole constant
in a fixed factor and the base word in a variable one. Use these words
as the list in that proof. Set

```math
\ell=2\operatorname{lcm}_i |u_i|,\qquad
 c=1+\ell |M_Y|^3,\qquad B=16(s+1)c,
 \qquad d=4B,\quad M=10d,\quad R=10M+\ell ,
```

where $`M_Y`$ is any recognizing monoid for $`Y`$. In that proof use the
trivial monoid for all lower-row product records. Their only purpose
there was to preserve lower membership during expansions. Here we
preserve the chosen factorization directly. We give the details since
using the monoid of $`U_N`$ could make the radius depend on $`N`$.

Suppose the window languages have no order-only separator. Fix any
target radius $`h`$ and order-only rank $`m`$. Follow the
[preparation of the two rows](bounded-separation.md#preparing-the-two-rows)
with these constants, $`s`$ in place of the list length and the actual
chosen factorization of the lower word in $`U_N`$. The exceptional
positions are still bounded by $`2R(s+1)`$, and the periodic phases
are still determined by any $`\ell`$ consecutive letters. The buffers,
zone selection and upper reservations use only the inequalities
$`B\ge16c`$ and the stated scales above it, the period divisibility,
the bounds on records and the list length. In particular the
[prescribed pairs](bounded-separation.md#reserving-upper-guard-occurrences)
already avoid all lower block joins on the lower exterior.

In the [simultaneous expansion](bounded-separation.md#simultaneous-expansion)
make one further restriction. For a free chunk choose the interval of
$`c`$ positions avoiding lower block joins on the exterior as well as
lower zone and periodic node endpoints in its interior. At most three
cuts of the latter kinds lie inside the chunk by spacing, and there
are at most $`s-1`$ joins. Cutting at all these places gives at most
$`s+3`$ pieces. The chunk has at least $`16(s+1)c`$ positions, which
suffices. The records at the $`c`$ cuts are now just the residue modulo
$`\ell`$ and at most three upper monoid elements, giving a repetition.
As in that proof, this makes the expansions permitted simultaneously
for the actual upper chunk and all participating upper witnesses.

Every physical lower repetition, prescribed or free, is now within
one original factor and has positive length divisible by $`\ell`$.
A constant factor is too short for any such repetition. Inside a
variable factor the added segment simply increases its exponent,
including when the repeated piece begins at a nonzero phase.
Indeed it starts and ends at the same phase, so the continuation
still follows the same periodic word. There is no change inside a
physical lower zone. All original lower bounds $`n_i\ge N`$ survive.
The upper monoid preservation and the
[formal changes at the target radius](bounded-separation.md#formal-changes-at-the-target-radius)
are unchanged. They give witnesses to nonseparation at arbitrary
$`h,m`$, proving the uniform radius claim.

## Testing all minimum exponents at once

At this fixed $`R`$, use the [order-only graph](separation.md#one-finite-graph-for-all-thresholds)
on window letters with their bit and padding predicates. For fixed
$`N`$, failure of separation is equivalent to existence for every
$`q\ge1`$ of a path satisfying the graph checks at threshold $`q`$, with
physical inputs in $`D_R(U_N)`$ and $`D_R(Y)`$. These path conditions
decrease with both $`N`$ and $`q`$. Thus a negative answer to (3a)
is equivalent to existence of a successful path for every common
threshold $`N=q`$.

For the lower physical input use a finite graph generating the
expression from left to right. Give each variable its own counter.
Start it at zero on entering the factor, tick it once per complete
copy of its word, and finish it on exit with the same threshold $`q`$.
Compose with the finite-state transducer producing $`D_R`$ by buffering
the next $`R`$ letters, using the prescribed padding at both ends.
This delays the output but retains every counter action. The transducer
and the first tape of the order-only graph synchronize their window
letters, allowing silent transitions independently. As in that graph,
split compound actions into paths and include active flags. This adds
only finitely many states and counters independent of $`q`$. Every new
counter has the required start, tick and finish discipline. Therefore
the [simultaneous pumping lemma](separation.md#pumping-all-checks-at-once)
decides the common-threshold question by one finite test.
This proves (3) and the theorem. $`\square`$

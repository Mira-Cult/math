# A quadratic radius is sometimes necessary with a fixed first language

For [positive-fragment membership](../README.md#positive-fragment-membership) use the two-variable logic
with order, successor and their structural complements on finite
words. A separator is positive in all unary predicates. Its
**window radius** here means a radius at which the two languages
are separable by a positive order-only two-variable sentence
on [padded windows](successor-membership.md#window-encoding).

**Theorem.** There is a fixed ordinary two-variable upward closed
language $`X`$ and a family of downward closed ordinary languages
$`Y_t`$ with deterministic automata of $`O(t)`$ states such that

* positive separation of $`X`$ from $`Y_t`$ is possible,
* both the least window radius and the least quantifier rank of
  a positive successor separator are $`\Theta(t^2)`$.

This holds even with one predicate. One can take $`Y_t`$ to have
a positive complement tested by local conditions and $`X`$ to be
piecewise testable on windows. By duality the second language
can instead be fixed.

The construction modifies the [scattered-triple example](pt-counterexample.md).
Two different tests of a long interval can each be run in linear
state count. An interval satisfying both can have quadratic length.
This allows two incompatible completions of its short windows.

## A fixed lower language

Use three bits $`p,b,c`$ with letters

```math
L=\{p\},\quad B=\{p,b\},\quad C=\{p,c\},
      \quad Z=\{b,c\},\quad T=\{p,b,c\}.
```

Use three further bits for a decoration $`\alpha,\beta,\gamma`$.
An error is a letter with base $`T`$ or with two or more decoration
bits. A valid letter has base in $`\{L,B,C,Z\}`$ and exactly one
decoration bit. A run of $`p`$ means a maximal consecutive interval
of $`p`$ positions.

Accept in $`X`$ if any error occurs. Otherwise require every letter
to be valid, and accept if either condition holds.

* An adjacent $`BC`$ occurs in that order.
* An adjacent $`BL`$ occurs before an adjacent $`LC`$, allowing the
  two pairs to share an $`L`$, and there is no scattered $`L,Z,L`$.

The second condition compares the starting positions of the two
adjacencies. All these tests are piecewise testable on radius-one
windows, using ordinary letter tests. A prescribed scattered pattern
is expressed with two variables by iterating strict future steps.

Under the exclusion of scattered $`L,Z,L`$, the two acceptance
patterns together say exactly that some run of $`p`$ contains a
$`B`$ and a later $`C`$. Indeed all $`L`$ positions are in a single
run, so the two adjacencies would lie in it. Conversely between
a $`B`$ and a later $`C`$ in one run, take the first such $`C`$ and
the last $`B`$ before it. They are adjacent or separated by $`L`$
positions only.

It follows that $`X`$ is upward closed. From a valid word a
letter increase without error only changes $`L`$ to $`B`$ or $`C`$.
This keeps any adjacent $`BC`$, preserves the exclusion when
present and keeps any ordered $`B,C`$ in one run. Errors persist
under all increases.

## Two periodicity tests

Take $`t\ge2`$, $`N=t(t+1)`$. For a marker $`\delta`$ and period $`d`$
let $`F(\delta,d)`$ require no two markers at positive distance
less than $`d`$, and a marker in every factor of length $`d`$.
This condition is closed under factors. A deterministic automaton
needs $`O(d)`$ states. Count the distance from the last marker,
or the initial gap if none has occurred, rejecting for a short
distance between markers or a marker-free stretch of length $`d`$.

The longest decoration word satisfying both $`F(\alpha,t)`$ and
$`F(\beta,t+1)`$ has length $`N-1`$. In a word of length $`N`$ the
first condition forces all positions in one residue class modulo
$`t`$ to carry $`\alpha`$, since each length-$`t`$ factor has exactly
one marker. The second forces an entire residue class modulo
$`t+1`$ to carry $`\beta`$. These two classes meet in the word
since $`t,t+1`$ are coprime. Conversely for positions $`1,\ldots,N-1`$
assign $`\alpha`$ at multiples of $`t`$, $`\beta`$ at multiples of
$`t+1`$ and $`\gamma`$ elsewhere. Call this decoration word $`D`$.

Define two languages of valid $`p`$ letters, allowing the empty word.

```math
\begin{array}{c|c|c}
       &\text{allowed bases}&\text{decoration test}\\ \hline
 U & L,C & F(\beta,t+1)\\
 V & L,B & F(\alpha,t)
 \end{array}
```

Both are closed under factors. In $`U\cap V`$ only $`L`$ is possible,
and the maximum length is $`N-1`$.

## The upper language

Reject from $`Y_t`$ if any error occurs. Otherwise accept if some
letter is invalid. On valid words accept exactly when every run
of $`p`$ belongs to $`UV`$. Thus a $`B`$ and a later $`C`$ in one run
are impossible, so $`X\cap Y_t=\varnothing`$.

The language $`Y_t`$ is downward closed. Without errors an invalid
letter stays invalid under decreases. Decreasing a valid letter
while keeping validity can only change $`B`$ or $`C`$ to $`L`$, which
preserves a given split into $`U`$ and $`V`$.

There is a deterministic automaton with $`O(t)`$ states. To test
$`UV`$ on a run use the longest prefix in $`U`$ and test the rest
in $`V`$. If a split exists, lengthening its prefix within $`U`$
leaves a suffix still in $`V`$ by closure under factors. The first
letter failing the $`U`$ test starts the $`V`$ test. Thus only one
counter of size $`O(t)`$ at a time is needed. Track any errors,
invalid letters and failed runs by finitely many flags.

### A positive local separator

Every valid $`p`$ word outside $`UV`$ has a factor outside $`UV`$ of
length at most $`N+2t`$. To see this, take a shortest bad factor
$`w`$. Let $`j`$ be the first position at which the prefix fails $`U`$,
and $`i`$ the last position at which the suffix fails $`V`$. Positions
are numbered from one. These indices exist, and $`j\le i`$ since
otherwise we could cut after $`i`$. A witness to failure of $`U`$
of length at most $`t+1`$ ends at $`j`$, and one to failure of $`V`$
of length at most $`t`$ starts at $`i`$. The interval from the
beginning of the first witness through the end of the second
cannot be split, so is all of $`w`$ by minimality.

The positions strictly between $`j`$ and $`i`$, if any, form a word
in $`U\cap V`$. Indeed deleting the last letter of $`w`$ permits a
split. This split has its cut before $`j`$ by the first witness.
Deleting the first letter permits a split with its cut at or
after $`i`$ by the second witness. Use closure under factors.
The intervening length is therefore at most $`N-1`$, proving the
bound.

Consequently $`Y_t^c`$ is positive and local. Accept on an error.
Otherwise require at every position some decoration bit and
$`p\vee(b\wedge c)`$, giving validity in the absence of errors.
Require a factor containing the bits of a prescribed bad valid
$`p`$ word of length at most $`N+2t`$, taking the disjunction over
these finitely many words. Such a match cannot turn a bad word
into a good one, since a valid increase only changes $`L`$ to
$`B`$ or $`C`$ and $`UV`$ is downward closed within valid $`p`$ words.
Conversely a failing run has such a factor. This gives a positive
separator by testing for a factor about a quantified
position with radius at most $`\lceil(N+2t-1)/2\rceil`$. The
fixed-shift translation adds at most that radius to the rank.
In particular $`Y_t`$ is ordinary.

## A lower bound at every order-only rank

Set $`r=N/2-1`$, $`d=2r+1=N-1`$. Use the following alphabet $`A`$ of
nonpadded radius-$`r`$ windows. Require all letters to be valid
with bases $`B,C,Z`$. Require every run of $`p`$ to have one of
the following forms.

* All letters have base $`B`$ and the decoration satisfies
  $`F(\alpha,t)`$.
* All letters have base $`C`$ and the decoration satisfies
  $`F(\beta,t+1)`$.

These conditions are inherited by factors and permit arbitrary
concatenation with a $`Z`$ separator. Write $`z`$ for $`Z`$ decorated
by $`\gamma`$. Form $`W`$ by listing all members of $`A`$ as words,
with $`z`$ between consecutive words and at both ends.

Regard $`D`$ as decorating a central factor of length $`d`$, with
positions $`1,\ldots,d`$. Write $`D_L`$ for that factor with base
$`L`$ throughout. On its left put a factor $`B_*`$ of length $`d`$
with base $`B`$, using $`\alpha`$ at positions divisible by $`t`$
and $`\gamma`$ elsewhere, numbering the positions $`1-d,\ldots,0`$.
On its right put a factor $`C_*`$ of length $`d`$ with base $`C`$,
using $`\beta`$ at positions divisible by $`t+1`$ and $`\gamma`$
elsewhere, numbering $`d+1,\ldots,2d`$. Thus the decorations
on $`B_*D_L`$ satisfy $`F(\alpha,t)`$ and on $`D_L C_*`$ satisfy
$`F(\beta,t+1)`$.

For arbitrary order-only rank $`m\ge1`$ let

```math
\begin{array}{ll}
 P=z^d W^m B_* ,& S=C_* W^m z^d ,\\
 x=P D_L S ,& y=P z S .
 \end{array}
```

We have $`x\in X`$ by the two adjacencies and exclusion of
$`L,Z,L`$. Every run of $`p`$ in $`y`$ belongs to $`U`$ or $`V`$,
so $`y\in Y_t`$.

The two radius-$`r`$ encodings agree on centers in $`P`$ except
its last $`r`$ positions and in $`S`$ except its first $`r`$.
Every intervening observation of $`y`$ belongs to $`A`$. Each
intervening observation of $`x`$ lies below a member of $`A`$.
Indeed its support cannot meet both $`B_*`$ and $`C_*`$. Replace
its $`L`$ letters by $`C`$ if it meets $`C_*`$ and by $`B`$ otherwise,
keeping the decorations. This is possible independently at
each center.

In $`D_r(y)`$ replace the intervening list by these dominating
observations. The resulting formal list lies above $`D_r(x)`$
pointwise. It agrees with $`D_r(y)`$ through ordinary order-only
rank $`m`$, since each exterior $`W`$ gives a full pass over $`A`$
at its centers, with all observations between the passes over
$`A`$. Apply the [middle-factor and concatenation lemmas](separation.md#approximating-ordinary-rank-equivalence).
Thus no positive order-only sentence of rank $`m`$ separates the
encodings. As $`m`$ was arbitrary, the least successful radius
is at least $`N/2`$, using projection for smaller radii.

A positive successor sentence of rank $`q`$ has an order-only test
on windows of radius at most $`q`$. In the [window translation](successor-membership.md#window-encoding),
eliminating one quantifier on a branch introduces at most one
one-step modality there. A strict past or future restriction,
including a distance-at-least-two restriction, uses only strict
modalities. During the translation at a shifted position a
one-step modality increases the absolute offset by at most one
and a strict modality never increases it. Consequently at most
$`q`$ offsets in either direction suffice. This proves the rank
lower bound too.

## A single predicate

Use the [binary block code](undecidable-separation.md#a-reduction-to-one-predicate)
$`c`$ on the six predicates with fixed length $`\ell=16`$. Write
$`D_0`$ for three ones beginning at a position. Let $`E`$ say that
some $`D_0`$ start sees a one at a forced-zero offset in its block,
or two $`D_0`$ starts have positive distance less than $`\ell`$.
Let $`G`$ require every position to belong to an interval of length
$`\ell`$ beginning at a $`D_0`$ start. Both tests are positive local
conditions. As in the [fixed covering code](covering-center.md#keeping-the-covered-language-positive-with-one-bit),
$`G`$ outside $`E`$ forces an exact parsing into complete code blocks.
Every coded word satisfies $`G`$ and avoids $`E`$, including the
empty word.

Use the binary languages

```math
X'=E\cup c(X), \qquad
              Y'_t=E^c\cap(G^c\cup c(Y_t)).
```

The lower language is fixed, ordinary and upward closed. Indeed
increasing a coded word either triggers $`E`$ or changes only the
data bits. On parsed words its ordinary pattern tests use the
starts in order, reading the bit and adjacency tests by fixed
shifts. Thus it is still piecewise testable on windows. The
upper language has a deterministic automaton of $`O(t)`$ states
by the fixed local tests and simulation on blocks.

Its complement $`E\cup c(Y_t^c)`$ is a positive separator. Use
$`E`$ or the conjunction of $`G`$ with the positive local test for
$`Y_t^c`$ translated to the code. Outside $`E`$, universal tests on
starts disjoin the positive test for a nonstart, and local
factor tests check the fixed data offsets of successive blocks.
This gives radius and rank $`O(t^2)`$, and shows in particular that
$`Y'_t`$ is downward closed and ordinary.

Conversely a binary separator on windows of radius $`s`$ restricts
to a separator on the original words on windows of radius
$`\lceil s/\ell\rceil`$. In the [offset pullback](undecidable-separation.md#a-reduction-to-one-predicate)
of the order-only sentence, represent a position by its block
and its offset. A bit or padding test at displacement at most
$`s`$ consults a block displaced by at most $`\lceil s/\ell\rceil`$,
using a bit or the inside and outside flags there. This preserves
positivity with two variables. Since $`X',Y'_t`$ contain the
respective codes, the lower bound on the original radius applies.
The rank lower bound follows from the same window translation
as before. Interchanging the languages and complementing the bit
exchanges the fixed side, since simultaneous complementation of
truth and all bits preserves positivity and rank after pushing
negations to atoms. This proves the theorem. $`\square`$

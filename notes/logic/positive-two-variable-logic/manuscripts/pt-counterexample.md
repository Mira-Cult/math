# A monotone language piecewise testable on windows requiring a third positive variable

For [positive-fragment membership](../README.md#positive-fragment-membership), the [preservation result for
threshold counts](ltt-preservation.md) fails when one can also test for a
scattered triple.
A word language is called piecewise testable on windows here if for some
fixed radius its padded window language is tested, on actual encodings,
by a Boolean combination of the presence of prescribed scattered words
of window letters. Arbitrary unary classifications of the finitely many
windows can be used in those patterns by a finite disjunction.

**Theorem.** Even on the binary alphabet there is a monotone language
piecewise testable on windows, hence ordinary two-variable definable
with order and successor, which has a predicate-positive three-variable
definition but no predicate-positive two-variable definition in that
same structural signature with complements.

## Three predicates

Use bits $`p,b,c`$ and write

```math
L=\{p\},\qquad B=\{p,b\},\qquad C=\{p,c\},
        \qquad Z=\{b,c\},\qquad T=\{p,b,c\}.
```

Accept immediately at any occurrence of $`T`$. Otherwise require that all
letters be in $`\{L,B,C,Z\}`$. Accept if there are adjacent $`B,C`$ in
either order. In the remaining case accept if each of the following conditions holds.

* Some $`B,L`$ are adjacent, in either order.
* Some $`C,L`$ are adjacent, in either order.
* There is no scattered occurrence $`L,Z,L`$.

This is piecewise testable on radius-one windows. All tests except the
last use just existence of individual window types, or their negations.
The last forbids a scattered triple of center types.

There is a positive three-variable description. The top test is
positive and the remaining validity test is
$`\forall x\,(p(x)\lor (b(x)\land c(x)))`$. On top-free valid words
the letters $`B,C`$ are tested positively by $`p\land b,p\land c`$.
Thus adjacent $`B,C`$ are a positive test. The condition excluding
$`L,Z,L`$ is the positive universal test

```math
\forall x\lt y\lt z\quad (b\lor c)(x)\lor p(y)\lor(b\lor c)(z)
```

with the order guard expanded by its structural complement.
In the absence of adjacent $`B,C`$, and under this exclusion, the
two adjacency requirements are equivalent to asking for some $`B,C`$
in either order in one consecutive interval of $`p`$-positions.
Indeed, all the $`L`$ positions lie in one such interval, so both
adjacencies place $`B,C`$ there. Conversely, on a path along this
interval between the two letters, one must see an adjacency to $`L`$
from each of $`B,C`$, since a direct adjacency is excluded.
For the interval test bind its two ordered endpoints existentially
and quantify a third position universally between them, requiring $`p`$.
This proves positive three-variable definability and hence monotonicity.

## No positive separator from the complement

Fix arbitrary radius $`r\ge1`$ and order-only rank $`m\ge1`$. Let $`A`$
be all nonpadded windows of length $`2r+1`$ over $`B,C,Z`$ containing
neither $`BC`$ nor $`CB`$ as an adjacent pair. Form a word $`W`$ by listing
every such window as a word, with a $`Z`$ between consecutive words
and one at either end. Put

```math
P=Z^{2r+1} W^m B^{2r+1},\qquad
     S=C^{2r+1} W^m Z^{2r+1},\qquad
     u=P L^{2r+1} S,\qquad v=P Z S .
```

The word $`u`$ is accepted by the last case and $`v`$ rejected.
The centered radius-$`r`$ encodings of $`u,v`$ share the outside
portions at the centers in $`P`$ except for its last $`r`$ positions
and in $`S`$ except for its first $`r`$ positions.
The intervening window word of $`v`$ is over $`A`$. Each intervening
window of $`u`$ lies below some member of $`A`$. No such window can
meet both the left $`B`$ run and the right $`C`$ run. Replace its $`L`$
letters by the adjacent kind of letter, or by $`B`$ if it meets
neither side. Choose independently for each window.

Replace the intervening window word of $`v`$ by that list of
dominating labels. This formal word lies above $`D_r(u)`$ pointwise.
It agrees on all ordinary order-only two-variable sentences through
rank $`m`$ with $`D_r(v)`$. Each $`W`$ in each common exterior supplies
a full pass over $`A`$, every window from the first such pass through
the last is in $`A`$, and one applies the middle-factor lemma and
concatenation of [the separation argument](separation.md#approximating-ordinary-rank-equivalence). Thus the window criterion of
[the separation proof](undecidable-separation.md#the-window-criterion) rules out a positive two-variable
definition. In particular separation from the complement fails
even when both disjoint inputs are piecewise testable on windows
and respectively upward and downward closed.

## One predicate

Use the same code as [the first-error example](successor.md#reducing-to-a-single-predicate), so a block is

```math
111100\,pbc\,00
```

with the three data values in positions $`6,7,8`$, numbering from
zero. Write $`D`$ for the positive unary test of four ones starting
at the current position, and use the positive error test that at
some $`D`$ there is also a one at offset $`4,5,9`$ or $`10`$. Accept at
an error and otherwise accept exactly the valid encodings of
accepted three-predicate words.

For a positive validity test in the no-error case, require that
every position be at one of the offsets $`0,\ldots,10`$ from a
complete start, namely a position satisfying $`D`$ with a position
at offset $`10`$. This is a disjunction of eleven fixed-shift unary
tests under universal quantification. When there is no error, any
two starts are at distance at least eleven. Indeed a second start
one to ten steps later would place one of its four ones at a
forbidden offset from the earlier start. Thus the covering condition
forces disjoint complete blocks covering the word, with every
required zero correct. There are no extra starts even at a partial
last block. Conversely every concatenation of blocks satisfies
the condition and has no error. This includes the empty word.

On valid encodings use $`D`$ for the domain of starts and a disjunction
over offsets $`1,\ldots,10`$ after some start for its complement.
Conjoin the domain test inside existential quantifiers and disjoin
its complement inside universal ones. Order on starts is unchanged.
Use the three positive shifted data tests, and for a test of adjacent
$`B,C`$ use a unary test of $`B`$ here and $`C`$ at offset eleven, or
vice versa. The shifts and completeness and coverage tests rebind
one other variable locally. This gives a positive three-variable
definition after adjoining the immediate acceptance on an error.

All tests of the binary language are still piecewise testable on
windows. On arbitrary binary words the error, failure of coverage
by complete starts, top and validity tests use only occurrences of
bounded windows. On valid encodings the adjacent-letter tests can be
read at a block start using forward offsets through $`11+8=19`$.
The scattered forbidden triple requires three starts with specified
data and uses only order between them. Radius $`20`$ suffices throughout,
using the padding to recognize missing positions.

A positive binary two-variable separator would pull back along this
fixed block substitution by the offset translation in
[the block reduction](undecidable-separation.md#a-reduction-to-one-predicate). Split a variable into an original position
and a finite offset, expand quantifiers over offsets, and reduce each
structural comparison to order, successor and their complements.
The block letters are constants or original bits. This would give
a positive two-variable definition of the original language, contrary
to the preceding proof.

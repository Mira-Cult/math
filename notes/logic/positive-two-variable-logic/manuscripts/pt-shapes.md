# The boundary for scattered pattern shapes

For [positive-fragment membership](../README.md#positive-fragment-membership) let $`p`$ be a
word on an abstract finite alphabet $`D`$, and speak of a test of
shape $`p`$ on windows when one fixes sets of window labels $`S_d`$
for $`d\in D`$ and tests whether some strictly increasing tuple of
positions realizes the corresponding sequence of sets.

**Proposition.** If $`p`$ has at least three constant runs, there is
a monotone binary language with no positive two-variable definition
with successor, tested by a Boolean combination of occurrences of
individual windows and a single occurrence test of shape $`p`$.
The sets $`S_d`$ can be pairwise disjoint. In particular this gives
a dichotomy for the allowed shapes together with the two-run
[preservation theorem](pt-two-runs.md), even allowing threshold
counts in the positive direction. The [three-variable theorem](pt-positive-three.md)
applies to all the monotone languages here. For length three the
construction below uses singleton sets.

## Exact labels for triples

Start with the [three-predicate language](pt-counterexample.md#three-predicates)
and its letters $`L,B,C,Z,T`$. We refine its binary encoding so
that testing the forbidden triple requires just three exact labels
of radius-eight windows.

Use $`G=00111100`$ and encode an original word by

```math
G\,(p_1 b_1 c_1 G)\cdots(p_n b_n c_n G),
```

where each data triple lists the original bits. The empty word
encodes as $`G`$. A delimiter $`D`$ is four ones starting at the current
position. In valid codes these start exactly two positions into each
$`G`$, since groups of three data bits are isolated by zeros.

Accept immediately if either a delimiter has a one at some offset
$`-2,-1,4,5`$, or two delimiters start at a distance from one to ten.
Otherwise require the exact code format and use the original acceptance
rule on the data triples. An error persists under raising. On a valid code,
raising any required zero creates an error at an old delimiter. Other raises just increase data bits.

For clarity the parsing test without errors may be taken positive.
Require delimiters beginning two steps after the first position and
five steps before the last, with those endpoints present. Require
every position to be at an offset in $`[-2,8]`$ from a delimiter.
These are fixed-shift tests. The spacing condition and the coverage
condition force all consecutive delimiter distances to equal eleven. A greater distance leaves the position nine steps after the earlier
delimiter uncovered. The endpoint tests and forced zeros now give
exactly the displayed format. Conversely every encoding passes these
tests and has no error.

On valid codes all original single-letter and adjacency tests are
local. At a delimiter the previous data, if present, occupy offsets
$`-5,-4,-3`$ and the following data, if present, occupy $`6,7,8`$.
Both error tests and the parsing conditions are Boolean combinations
of individual radius-eight window occurrences. For a pair of close
delimiters, the two groups of four ones together span at most fourteen
positions. For coverage at a position the candidate delimiter starts
lie at offsets $`[-8,2]`$, so their four-one tests fit in its window.
The fixed endpoint tests are read at the first and last positions.

Let $`a,b,c`$ now denote the exact radius-eight window labels centered,
respectively, on the first data bit of an $`L=100`$ triple, the first
data bit of a $`Z=011`$ triple, and the second data bit of an $`L=100`$
triple. These windows are fixed independently of all neighboring
data and even of the endpoints, because the guards on both sides
have length eight. Their roles are unambiguous. The first two
windows show a delimiter at offset $`-6`$, the last at offset $`-7`$,
and the data distinguish the first two. Thus these labels are
pairwise distinct. The presence of $`abc`$ as a scattered subword on
windows is exactly the presence of $`L,Z,L`$ as a scattered subword
of data letters, since the $`Z`$ triple cannot coincide with an $`L`$
triple. Alternatively,
using the first data bit of $`L`$ again for the final label tests the
same exclusion by $`aba`$. Either test by itself is the only scattered
test beyond single windows.

The positive three-variable definition can be retained directly.
The error and parsing tests above are positive. Relativize the
original positive definition to delimiters followed by data, using
$`D`$ and existence of a position at offset eight as the domain.
Its complement on codes is the disjunction of being at a nonzero
offset in $`[-2,8]`$ from a delimiter and being a delimiter without
a position at offset eight. This is positive too. Read bits by the
offsets $`6,7,8`$ and adjacency by the next delimiter eleven steps
ahead with the requisite data tests. No variable count increases.

Finally the fixed-prefix code preserves nondefinability. Pulling a
positive binary two-variable definition back to the original word,
represent each variable either by one of the eight constant prefix
positions or by an original position and an offset in its eleven-bit
block. Expand quantifiers over these cases, by disjunction for
existence and conjunction for universality. The variable keeps the
same name on the original position branch. Comparisons between two
block positions translate as in [the fixed-block reduction](undecidable-separation.md#a-reduction-to-one-predicate). Two
constant positions give constants. Between a constant and a block
position the order is fixed, and successor can only be from the last
constant to offset zero of the first original position, tested by
a positive structural formula. Its complement is structural as well.
Bit tests are constants or original bits. The translation includes
the empty original word, and would contradict the three-predicate
nondefinability.

## Arbitrary shapes

Write $`p=X a b^m c Y`$, where $`m\ge1`$, $`a\ne b`$, $`b\ne c`$,
by taking a complete internal run and one neighboring letter on
either side. There is no restriction on $`X,Y`$ or on whether $`a=c`$.

Use the one-predicate construction above with a
longer guard $`G=00111100\,0^m`$, and with $`|X|`$ fixed zero bits
prepended to the code and $`|Y|`$ fixed zero bits appended. Require
length at least $`|X|+|Y|+|G|`$, accepting immediately if any of
these fixed outer bits is raised. In the remaining interior use
exactly the rule there for codes $`G(d_1G)\cdots(d_nG)`$ where each
$`d_i`$ is a data triple. Test for an error at any four-one delimiter
having a one at offset $`-2,-1,4,5,\ldots,5+m`$, or for two closer
than $`11+m`$ delimiter positions. In the absence of an error require
the exact code format and apply the original three-predicate rule.
All parsing and error tests are Boolean combinations of individual
window occurrences for a sufficiently large fixed radius. Indeed
require the two endpoint guards, the stated spacing, and coverage
of all positions in the interior by the intervals of offsets
$`[-2,8+m]`$ from delimiters. Each condition examines only bounded
displacements and bounded distances to the word ends. In particular
the use of an exterior of fixed length is a local test. The same
holds for single data tests and the two neighboring data triples
around a guard.

A change to any required zero creates an error at a surviving
delimiter or in the fixed exterior. Data increases preserve membership
of the decoded word, so the language is monotone. A positive
two-variable definition would pull back along this fixed block code
as before, splitting each quantifier into its constant-position cases
and the cases of original positions with offsets. The fixed suffix
uses a last-position test for its adjacency to the final block.
A comparison across the fixed prefix and suffix may use the positive
structural emptiness test on the original word. Thus nondefinability
follows from the three-predicate example.

It remains to express the original exclusion of $`L,Z,L`$. Assign
at most one abstract symbol to each position of a correctly parsed
word as follows, leaving all other positions unassigned.

* At the $`|X|`$ initial and $`|Y|`$ final positions assign $`X`$ and $`Y`$,
  respectively, in order.
* For an $`L`$ data triple assign $`a,c`$ to its first and second positions.
* For a $`Z`$ data triple assign $`b`$ to the first $`m`$ positions of its
  following guard.

These are tests of the individual radius-$`R`$ label for one sufficiently
large $`R`$. A position sees the bounded displacement to its relevant
delimiter and data triple or its distance to an endpoint in the
fixed exterior. Set $`S_d`$ to the labels assigned $`d`$. Classifications
are disjoint on valid codes, and one may resolve any collisions on
other labels by fixed priority without affecting the test.

Any occurrence of shape $`p`$ has its $`a b^m c`$ portion inside the
code because at least $`|X|`$ positions precede it and at least $`|Y|`$
follow it. Conversely any interior occurrence of that portion extends
by the fixed $`X,Y`$. This interior occurrence requires two distinct
$`L`$ data triples with at least one $`Z`$ triple between them, and those
three triples suffice. The reasoning also covers $`a=c`$. Hence the
one shape test detects exactly the excluded scattered triple. This completes the proof. $`\square`$

# Boolean combinations do not restore decidability with successor

For the successor part of [positive-fragment membership](../README.md#positive-fragment-membership), let
$`\mathcal C`$ consist of the languages of predicate-positive
two-variable sentences with order, successor and their structural
complements. Write $`\mathcal B`$ for its Boolean closure. Use finite
words over $`2^P`$, ordered at equal length by pointwise inclusion
$`\preceq`$.

**Theorem.** Separation of two regular languages $`X,Y`$ by a member
of $`\mathcal B`$ is recursively enumerable complete under computable
many-one reductions. This holds with one predicate, one fixed
language, $`X`$ upward closed, $`Y`$ downward closed, and $`X,Y`$
disjoint, simultaneously. On the constructed instances either
a separator belongs already to $`\mathcal C`$ or there is no
separator even in $`\mathcal B`$.

In contrast, separation by Boolean combinations of positive
order-only tests at any [fixed radius](mutual.md) is decidable.
For the upper bound in the theorem enumerate Boolean combinations
and check regular inclusions.

We adapt the [machine reduction](undecidable-separation.md).
There a word carries only lower stages and the other only upper
stages. To handle Boolean combinations we need comparisons in
both directions for the **same two words**. We give both words
the full alternating list of stages. Private switches between
stages force an offset of the two lists during a comparison.
Opposite phase increments now depend on the word, including
when two stages of the same kind are compared.

## The two languages

Use the [machine, clock and payloads](undecidable-separation.md#machine-and-packets)
of the preceding reduction, based on the
[fixed universal simulator](../references.md#sources).
The initial payload $`c_0`$ depends on the input. The partial
deterministic transition $`f`$ is undefined at halting and adds
two clock symbols at each step. Lower packets are a header and
a payload, and upper packets a header and the right-padded
columns of $`(c,f(c))`$. An upper packet thus has source and
target projections. Valid packets form effective regular
languages. Each header carries a phase in $`\mathbb Z/3\mathbb Z`$.

For $`n\ge1`$ the stage list is

```math
H,\ D_0,\ U_1,\ D_1,\ U_2,\ldots,
                     D_{n-1},\ U_n,\ L .
```

Equivalently start with $`H,D_0`$, append $`U_j,D_j`$ for
$`1\le j<n`$, and finish with $`U_n,L`$. The two words choose
$`n`$ independently. The high and low dummies $`H,L`$ are
nonempty runs of respective new letters $`h,l`$. Normal lower
stages $`D_i`$ and upper stages $`U_j`$ have the format of
[normal stages](undecidable-separation.md#the-two-regular-languages)
with the following conventions.

* Store indices modulo three, on all letters of the stage.
  Each upper stage also stores a common bit on its letters,
  the parity of the clocks of all its packets.
* Use at least four packets, lower in $`D_i`$ and upper in $`U_j`$.
  Use ordinary gaps $`e`$ before, between and after packets in
  arbitrary numbers. Special gaps $`s`$ are allowed there only
  with at least two packet headers earlier and two later in
  that stage.
* The first phase of each stage is free. Successive header
  phases in each normal stage increase by one in $`X`$ and
  decrease by one in $`Y`$, for **both** kinds of stage.
* In $`X`$ only, prescribe $`c_0`$ for every packet in the very
  first $`D_0`$. There is no condition at later returns to
  index zero.

Insert one switch between every two successive stages, from
disjoint switch alphabets for $`X,Y`$. Use a starting switch
from $`H`$ to $`D_0`$, a rising switch from $`D_i`$ to $`U_{i+1}`$,
a falling switch from $`U_j`$ to $`D_j`$, and a terminal switch
from $`U_n`$ to $`L`$. Store the indicated index residues on
the switches. Thus both languages are regular, and $`Y`$ is
fixed.

## The alphabet order

Use a three-level partial order. The bottom consists of normal
lower letters and $`l`$, the top of normal upper letters and $`h`$,
and the middle of all switches. Within a level only equality
is allowed. Between bottom and top use the
[packet comparisons](undecidable-separation.md#allowed-comparisons).

* A normal lower letter of index $`i`$ can be below a normal
  upper one of index $`j`$ only for $`j=i+1`$ using the source
  projection, or $`j=i`$ using the target projection. Headers
  match headers of equal phase. Payload cells match columns
  with the same projected symbol. Gaps $`e,s`$ match gaps
  $`e,s`$ or columns with padding in the indicated projection.
* $`h`$ is above all normal lower letters of index zero. The
  letter $`l`$ is below all normal upper letters with odd bit.

Each switch lies above a special gap $`s`$ of its incident lower
stage and below a special gap $`s`$ of its incident upper stage,
with the indicated stage residues. Use $`h`$ in place of the
upper gap at the starting switch and $`l`$ in place of the lower
gap at the terminal switch. The upper gap for a terminal switch
must have odd bit. These requirements refer to the kinds of
letters that can compare, with no requirement that the switch
be adjacent to a special gap in its own word. There are no
other strict comparisons. The order is transitive since every
bottom-to-top comparison through a switch is already allowed.
Realize it by giving each symbol its principal downset as its
set of predicates. This finite alphabet is fixed independently
of the machine input.

## Halting implies positive separation

Use the [window criterion](undecidable-separation.md#the-window-criterion).
If there is no positive separator then for every $`r,m\ge1`$
there are $`x\in X,y\in Y`$ and two formal words of windows with

```math
D_r(x)\equiv_m F\preceq G\equiv_m D_r(y).
```

Here $`D_r`$ uses centered windows with outside padding and
$`\equiv_m`$ denotes ordinary two-variable rank equivalence with
order alone. Read $`F`$ as the first row and $`G`$ as the second.

Suppose the true run halts after $`d`$ steps, with actual
payloads $`c_0,\ldots,c_d`$. Choose $`r`$ greater than their
lengths and $`m=20(d+5)`$. As in the
[halting proof](undecidable-separation.md#halting-implies-separation),
inspect the first $`2d+6`$ switches of each row, or all if fewer.
Split at the first remaining switch, detected by the center
symbol, using the [first-occurrence rank bound](separation.md#approximating-ordinary-rank-equivalence).
The order and kinds of the inspected switches agree with the
physical words, including whether they end early. Every complete
stage between these cuts, also the initial stage and any final
stage reached, agrees through ordinary rank at least six with
the physical stage. In particular it has the right center
letters, stage residue, parity if applicable, at least four
headers if normal, and the special-gap condition. Every formal
header window occurs in the corresponding physical stage.

**Order of switches.** The starting switch of the first row
must come first, since the other switch requires a lower gap.
The next switch must be the starting switch of the second
row, since a rising switch of the first cannot match $`h`$.
From $`D_i,D_i`$ the forced order is as follows.

1. The second row rises to $`U_{i+1}`$. The first row cannot
   rise against $`D_i`$.
2. The first row rises to $`U_{i+1}`$. A fall in the second
   row would require a lower gap of index $`i+1`$, or $`l`$ for
   a terminal switch.
3. The first row falls to $`D_{i+1}`$ or makes its terminal
   switch. The second row cannot switch against an upper
   stage.
4. After an ordinary fall of the first row, the second must
   fall to $`D_{i+1}`$. It cannot make a terminal switch
   against $`D_{i+1}`$, and the first row's next rise would
   require an upper gap of index $`i+2`$.

No two switches match. In each of these steps a next switch
is required by at least one still nonterminal row. Its absence
in the other row cannot bypass the indicated comparisons.

**Colors in an overlap.** Consecutive inspected switches with
normal stages between them delimit an overlap, excluding the
switches. In order the normal overlaps have types

```math
(D_i,D_i),\quad (D_i,U_{i+1}),\quad
 (U_{i+1},U_{i+1}),\quad (D_{i+1},U_{i+1}),\quad\ldots .
```

In an equal-level overlap one of the two full stages is
included, so there are at least four paired headers. In a
mixed overlap the stage already present at its start ends
at the next switch. Its matching special gap at the start
has at least two headers later in that stage. All headers
are paired, and phases at paired headers are equal.

A header color is its next $`r`$ payload symbols, stopping
at the end symbol if reached. Use the source projection on
an upper packet in a rising mixed overlap and the target in
a falling one. In an equal-upper overlap use the source in
both rows. The colors agree at paired headers. This uses just
the two compared windows, since they come from actual packet
headers and the comparisons enforce equality through the first
end symbol or the truncation. Padding in a projected column
starts only after the corresponding end symbol.

Every color in an overlap occurs earlier in the older stage,
using the same projection as in this overlap. Indeed, at its
first paired occurrence in the overlap a color missing earlier
would be appearing for the first time in both stages. The phase
there and at the nearest preceding and following headers,
whenever present, agree with those at the corresponding first
occurrence in each physical stage. This follows from ordinary
rank six, splitting at the first header of the given color and
then at the nearest header on either side. One such neighbor
is inside the overlap, and the two neighbor headers are
synchronized. Equality of the paired phases at both headers
contradicts the opposite phase increments. This is the
[first-color argument](undecidable-separation.md#halting-implies-separation),
now also used on equal levels.

**Propagation.** The initial $`(D_0,D_0)`$ overlap has only
$`c_0`$ by the requirement in the first row. Suppose now that
all lower headers in $`(D_i,D_i)`$ have payload $`c_i`$.

* In $`(D_i,U_{i+1})`$ all colors occurred earlier in the
  first row's $`D_i`$. For $`i=0`$ its entire first stage has
  the prescribed payload. For $`i>0`$ its earlier portions
  are the preceding falling mixed overlap and the equal-lower
  overlap, both with $`c_i`$ by the induction. Thus all upper
  sources are $`c_i`$, including the full end symbol. This is
  impossible for $`i=d`$.
* For $`i<d`$ the upper packets have target $`c_{i+1}`$ and
  even clock parity. In $`(U_{i+1},U_{i+1})`$ all source colors
  occurred earlier in the second row's upper stage, hence
  they are again $`c_i`$. These packets too have target
  $`c_{i+1}`$, by determinism. The first row's next switch
  cannot be terminal since the second row's stage bit is
  even.
* In $`(D_{i+1},U_{i+1})`$ all target colors occurred earlier
  in the second row's upper stage. Both earlier portions
  have target $`c_{i+1}`$, so all lower payloads here are
  $`c_{i+1}`$. The same holds in the ensuing equal-lower
  overlap, using the earlier portion of the first row's
  $`D_{i+1}`$.

This proves the induction up to the contradiction at $`i=d`$.
Only the inspected switches are used. Thus a positive separator
exists on a halting input.

## Nonhalting rules out Boolean separation

Fix any radius $`r`$ and required window rank $`q`$, both positive.
We produce one pair of words $`x\in X,y\in Y`$ with
$`D_r(x)\sim_q D_r(y)`$, meaning agreement on all positive
two-variable order-only sentences through rank $`q`$. This suffices
by the [window translation](successor-membership.md#window-encoding),
taking a common radius and rank for the finitely many positive
sentences in any Boolean combination.

Choose $`n\ge2`$ with $`2(n-1)>2r+2`$, common to the two words.
At $`D_i`$ use only $`c_i`$. At $`U_j`$ for $`j<n`$ use only the
transition from $`c_{j-1}`$ to $`c_j`$. At $`U_n`$ use that same
prescription with one extra clock symbol on both sides of
the transition. This is still valid, with odd bit.

In each normal stage repeat the three packets of the prescribed
payload or transition in the respective phase order, then a
special gap, with ordinary gaps of length at least $`10r+10`$
between every two such items and at the stage ends. Use at
least $`2q+6`$ complete repetitions and append another triple of
packets after the last special gap. Use a central cut inside a
long ordinary gap between repetitions. The dummies have the
same large lengths in both words and the same central cuts,
leaving at least $`q+2r+2`$ positions on either side.

For a normal stage let $`A`$ consist of the radius-$`r`$ windows
occurring in its isolated patterns with indefinitely extended
ordinary gaps on both sides. These patterns are one packet in
any phase, one special gap, or just ordinary gaps. The central
cut can be chosen so $`A`$ is supported there at level $`q`$ in
**both** window words. Indeed there are $`q`$ full repetitions
immediately on either side, using half-spacers between them.
The order of phases does not affect the set of windows.
For a dummy take the singleton alphabet of its constant window.

Consider the factors of the two window words between the
central cuts of any consecutive stages. Denote the alphabet
at the low stage by $`A`$ and the one at the high stage by $`B`$,
independently of their order. The two factors are both over

```math
\uparrow A\cap\downarrow B .
```


To verify this, a window meets at most one switch, packet or
special gap.

* Near a switch take a low special gap and a high special
  gap at the switch offset, in otherwise ordinary gaps of
  their respective stages. Use the dummy's constant window
  where applicable. The order on switches and the gap
  comparisons give both bounds, including the odd bit at
  the terminal switch.
* Away from switches, gaps match corresponding gap patterns
  or ordinary gaps. The initial and terminal dummies compare
  with all required normal letters, since the first lower
  index is zero and the last upper bit is odd.
* Between two normal stages, project the upper packet to
  source at a rise and target at a fall, replacing projected
  padding by ordinary gaps. With the indefinite tails this
  gives the same isolated lower packet, at the same phase.
  Thus each upper packet window admits a lower match, and
  each lower packet window an upper one. For the last rise
  the projected source contains one extra clock symbol. As
  in the [one-direction construction](undecidable-separation.md#nonhalting-implies-nonseparation),
  this does not change the set of windows. The original clock
  run already has length greater than $`2r+2`$, so no window
  can see both ends, and the constant clock window occurs
  in either pattern.

This gives [test 3 for mutual comparison](mutual.md#the-three-kinds-of-factors)
at each rise and its order dual at each fall. Explicitly, at
a rise insert letters over $`A`$ at the first cut in the first
row to compare with the second row's entire factor, then insert
letters over $`B`$ at the last cut of the second row to compare
with the first row's factor. At a fall use the high alphabet
in the second row at the first cut, then the low alphabet in
the first row at the last cut. Interchange the rows for the
reverse comparison. All insertions preserve ordinary rank
$`q`$, since the cuts have full passes on both sides. The
initial and final pieces in the dummies are identical.
Thus the required mutual comparisons hold.

## Binary coding and opposite monotonicities

There is never a pointwise comparison from $`X`$ to $`Y`$, even
on a nonhalting input. On physical words the switch argument
forces an initial $`(D_0,D_0)`$ overlap including every header
of the second row's first lower stage. Consecutive paired
headers there cannot have both equal phases and opposite
phase increments.

Apply the [binary block code](graph-hardness.md#a-binary-code-and-arbitrary-directed-graphs)
of length $`\ell`$ to the two languages. Pointwise comparison
between valid encodings is equivalent to comparison before
coding, so no such pair exists. In the halting case translate
the positive separator by taking its order-only test on windows.
Quantify over block starts and read the bits of each required
shifted block by fixed offsets. Inside and outside tests at a
shifted block use the presence or absence of the position at
the corresponding multiple of $`\ell`$. A start and a nonstart
are both positive unary successor tests on valid encodings,
by the code. Thus the resulting sentence is positive and
separates the two coded languages.

For nonhalting, at target binary radius $`h`$ take the preceding
construction at uncoded radius $`r\ge h`$. Each uncoded window
determines a length-$`\ell`$ block of binary windows of radius
$`h`$, and this substitution preserves order including equality
of padding patterns. It also preserves ordinary order-only
rank equivalence by the [block substitution argument](graph-hardness.md#realizing-the-comparisons).
Apply the substitution to the two pointwise comparisons of
ordinary rank-$`q`$ representatives just constructed, one in
each direction. This proves mutual positive rank-$`q`$
comparison of the actual binary window words and rules out
a Boolean separator.

Finally take the upward closure of the first binary language
and the downward closure of the second. These effective regular
languages are disjoint since there was no pointwise comparison.
The positive separator on a halting input still separates by
monotonicity. On a nonhalting input the original witnesses
are still present. Only the first language varies. This proves
the theorem.

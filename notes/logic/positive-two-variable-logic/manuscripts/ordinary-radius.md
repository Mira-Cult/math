# Bounding the ordinary window radius from a deterministic automaton

This gives a quantitative prerequisite for the
[one-sided positive separation bound](simultaneous-radius.md)
in [positive-fragment membership](../README.md#positive-fragment-membership). The next theorem itself
uses ordinary logic throughout.

**Theorem.** Let a complete deterministic automaton of $`n\ge1`$
states on a finite alphabet $`\Sigma`$ recognize a language $`L`$
of finite words, including the usual empty-word case. If $`L`$
is ordinary two-variable definable with order and successor,
membership is tested by an ordinary two-variable order-only
sentence on [padded windows](successor-membership.md#window-encoding)
$`D_r`$ with $`r=O(n^5)`$, independently of alphabet size and
of the rank of a given definition.

Conversely every such window test gives an ordinary definition
by fixed shifts. The proof gives a finite criterion and an
explicit order-only rank bound as well.

## One repeated walk on both sides

Write $`Q`$ for the automaton state set and $`p w`$ for the action
of a word on a state $`p`$. First identify states accepting the same
continuations. This gives a deterministic quotient, since reading
the same letter preserves this equivalence. Its size is still at
most $`n`$. Use

```math
B=1+n^5,\qquad r=4B,\qquad k=2n^2+4 .
```

Nonpadded letters of the alphabet $`\Gamma`$ of $`D_r`$ are edges
between vertices of $`\Sigma^{2r}`$ in the
[walk interpretation](simultaneous-flat.md#words-walks-and-comparisons).
For such a walk write its name also for the word of its center
letters on $`\Sigma`$. All state actions below read the centers.

Assume ordinary definability with successor. Let $`A`$ be a nonempty
set of these edges. Let $`E`$ be a closed walk from a vertex $`v`$
over $`A`$, visiting every edge in $`A`$, whose action on $`Q`$ is
idempotent. Let $`W`$ be **any** closed walk from $`v`$ over $`A`$,
possibly empty. We claim

```math
pE=p\quad\Longrightarrow\quad pWE=p
                      \tag{1}
```

for every reachable state $`p`$.

Put $`q=pWE`$, so $`qE=q`$. Choose $`s`$ reaching $`p`$ and let $`t`$
be an arbitrary suffix. It suffices for any $`h,m\ge1`$ to construct
two words with the same respective outcomes as $`s t`$ and $`s W E t`$
that agree through ordinary order-only rank $`m`$ on $`D_h`$. Indeed
the window translation supplies some such test for $`L`$. We only
need equality of acceptance on the suffix $`t`$, since this suffix
was arbitrary.

In the graph on $`Q^2`$ where both states read the same letter, let
$`C`$ be the strong component of $`(p,q)`$. It contains the closed
walk labeled $`E`$ based at this vertex. Thus every factor of the
two-sided repetition of $`E`$ can be read inside $`C`$. In particular
**every factor of length at most $`2r+1`$** of

```math
\cdots E E\,W\,E E\cdots
```

can be read in $`C`$. Indeed, before reading centers this is a
two-sided walk on $`A`$. Overlap forces its factors of length
$`2r+1`$ to be the underlying words of the edges at the respective
centers, and every such edge occurs on $`E`$. This includes both
joins of $`W`$, regardless of the length of $`E`$.

### Increasing the observation radius

Take $`a`$ large enough that $`E^a`$ has length at least $`10B`$.
Put $`Z=E^a W E^a`$. Read $`Z`$ on the single actual run from $`p`$
to $`q`$. Partition it into chunks of length in $`[B,2B)`$, taking
length $`B`$ at the ends. This is possible by adding any remainder
to an interior chunk.

For each pair of adjacent chunks fix a walk in $`C`$ spelling
that pair. This exists since its total length is less than
$`4B`$. In addition, for the very first chunk take the walk
along $`E`$ starting at $`(p,q)`$ and for the last take the walk
along $`E`$ ending at $`(p,q)`$, using repetitions as needed.

Each chunk now has two such walks covering it. At each cut in
the chunk record its actual state and the two vertices there
in these walks. There are at most $`n(n^2)^2=n^5`$ records, so
two cuts have identical records. Repeat the nonempty intervening
piece to $`4h+4`$ copies in total. Do this once in each chunk.

The resulting $`Z'`$ still takes $`p`$ to $`q`$. Each recorded walk
remains a walk in $`C`$, with the same endpoints. Thus every
length-$`(2h+1)`$ factor of

```math
\cdots E E\,Z'\,E E\cdots
```

can be read in $`C`$. Inside $`Z'`$ the factor fits in two adjacent
chunks, since each expanded chunk has length greater than $`2h`$.
At the joins the extra walks for the first and last chunks
give the assertion, as the full $`E`$ turns return to $`(p,q)`$.
The lifts on overlapping factors may differ.

### The same full passes on the two words

Let $`\Lambda`$ be the alphabet of all words of length $`2h+1`$
read on walks in $`C`$. Choose a closed walk $`D`$ based at $`(p,q)`$
containing a realization of each such word as a factor. This is
possible by strong connectivity, and we can keep the chosen
realizations at least $`h`$ places from either end by taking
extra turns of $`E`$. Now use the two words

```math
\begin{array}{l}
     s\,E^b D^m E^b\phantom{Z'} E^b D^m E^b\,t,\\
     s\,E^b D^m E^b Z' E^b D^m E^b\,t
 \end{array}
```

with $`b`$ large enough that $`|E^b|>2h`$. Both $`E`$ and $`D`$ fix
$`p`$ and $`q`$. Hence the states before $`t`$ are $`p`$ and $`q`$,
respectively.

In the radius-$`h`$ encodings each displayed $`D`$ supplies a full
pass over $`\Lambda`$ at its centers. All labels from the first
pass to the last are in $`\Lambda`$. Indeed the $`E,D`$ joins
are joins of walks at $`(p,q)`$, and the preceding argument
covers all observations meeting $`Z'`$. The two encodings agree
from the beginning through the left passes and from the right
passes to the end. The
[middle-factor and concatenation lemmas](separation.md#approximating-ordinary-rank-equivalence)
give the required agreement through rank $`m`$. This proves (1).

## Two different guards

A pass over an alphabet is a finite word over it containing
every letter of it. Consider actual encodings

```math
D_r(x)=P\,I\,U\,J\,S,\qquad
             D_r(y)=P\,I\,V\,J\,S ,
```

where $`I,J`$ are each a product of $`k`$ full passes on the same
nonempty nonpadded alphabet $`A`$ and $`U,V`$ are arbitrary lists
on $`A`$, possibly empty. We show that

```math
x\in L\ \Longleftrightarrow\ y\in L .
                         \tag{2}
```


In every other pass of $`I`$ choose one occurrence of a fixed
$`\gamma\in A`$. At the cut before that letter record the states
of the two runs. Two cuts have the same record. The factor
between them is a walk over $`A`$ returning to the initial vertex
$`v`$ of $`\gamma`$. It contains an entire intervening pass and
returns both runs to the same respective states as at the first
cut. Do the same in $`J`$ with the **same** letter $`\gamma`$.
We obtain two walks, both from $`v`$ to $`v`$, each visiting
all of $`A`$.

Raise the two walks separately to powers $`E,F`$ acting idempotently
on $`Q`$, for instance exponent $`n!`$ in each case. Every orbit
of a transformation enters a cycle within $`n`$ steps and the
cycle length divides $`n!`$. These powers preserve the specified
runs at both ends of the respective walks.

Write $`p`$ for the common state at the first left cut, and
$`u,w`$ for the two walks between the end of the selected left
walk and the beginning of the selected right walk. Both go
from $`v`$ to $`v`$ over $`A`$. We have $`pE=p`$, and the states
after the selected right walk are $`p u F,p w F`$. The identity
(1) applies first to $`p`$ with the insertion $`u F`$, giving
$`p u F E=p`$. It also applies to $`p u F`$, fixed by $`F`$,
with the insertion $`E w`$. Hence

```math
p u F = p u F E w F = p w F .
```

This proves (2), since the remaining suffixes are identical.
In particular the proof never requires transferring a chosen
run from one guard to the other.

## From replacements to an ordinary definition

The property (2) for the indicated $`r,k`$ already suffices for
definability on $`D_r`$. Let $`s`$ be the size of the window alphabet
$`\Gamma`$, for instance $`s=(|\Sigma|+1)^{2r+1}`$ allowing all
padding patterns. Use the
[order-only relation](separation.md#approximating-ordinary-rank-equivalence)
$`H_{q,\Gamma}`$ with $`q=k+1`$. Two words agreeing to ordinary rank

```math
f_s(q)=q s(s+1)+s
```

belong as a pair to this relation.

Suppose two valid encodings form a pair in $`H_{q,\Gamma}`$.
We convert the first to the second by replacements of the kind
in (2). In the expression for $`H`$ every factor copied literally
can be kept. In the first alternative process its recursive
factors separately. In the second alternative on some nonempty
subalphabet $`A`$, the two rows have matching listed letters
in each of at least $`q`$ full passes on each side. Their
intervening recursive subfactors can be different. All letters
of this invocation belong to $`A`$ and each member of $`A`$ occurs
at least twice. Thus $`A`$ is nonpadded, since any given padded
window occurs at most once in a valid encoding.

Choose a matching listed letter in the last left pass and a
matching listed letter in the first right pass. Replace the
whole open interval between them on the first row by the open
interval on the second row. This is valid because the two
boundary edges agree at the respective joins, so even an empty
inserted interval respects the overlaps. A nonpadded internal
replacement with these same vertices preserves validity. The
unchanged portions of the first row have at least $`q-1=k`$
whole $`A`$ passes on either side, and all intervening letters
are in $`A`$. Include any partial passes through the chosen
letters in the adjacent full passes. This is precisely an
allowed replacement.

It remains to process the recursive subfactors exterior to these
two listed letters. They are untouched and can be converted by
induction in their current context. Each inductive operation has
its own matching boundaries and full passes within its invocation,
so is valid in any such context. This proves the conversion.
Hence (2) implies that $`L`$ is constant on ordinary rank-$`f_s(q)`$
classes of valid encodings. A finite union of the accepting
classes gives the claimed order-only test. This proves the
theorem. $`\square`$

For fixed $`r,k`$ one can check (2) directly. Enumerate $`A`$, read
$`P,I,J,S`$ in sync with regular checks for the full passes,
and read $`U,V`$ independently. On each row check validity of
the encoding and the respective automaton run on the centers.
A difference of outcomes is a finite reachability test.

## Consequences for positive separation

Use a fixed finite predicate set and explicit automata of total
input size $`N`$. Suppose one side has an ordinary definition with
successor and is monotone in the direction of the
[one-sided theorem](simultaneous-one.md). No input formula or
bound on its window radius is needed.

* For deterministic automata use a polynomial ordinary radius
  by the theorem above. The
  [positive separation radius](simultaneous-radius.md) is then
  at most singly exponential in $`N`$.
* For nondeterministic automata determinizing the ordinary side
  costs at most an exponential number of states by tracking its
  reachable subset. The ordinary radius is at most exponential
  and the positive separation radius at most doubly exponential.
  This case also applies if one of the two relevant monotone
  closures has the ordinary definition. Guessing original
  letters gives nondeterministic automata for the closures
  without increasing state counts.

If the qualifying side is unknown take the larger bound, using
projection of windows. The [decision space and rank estimates](simultaneous-radius.md#decision-space-and-separator-rank)
are polynomial space and at most exponential rank in the full
window alphabet size plus input size. That alphabet size is at
most exponential in the positive separation radius. Thus in the
deterministic case decision uses at most doubly exponential space
and separator rank is at most triply exponential. In the
nondeterministic case these upper bounds are respectively
triply and quadruply exponential. These are upper bounds under
the stated promises. No matching complexity lower bound is
asserted.

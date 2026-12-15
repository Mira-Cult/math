# Locally threshold testable inputs

For [positive-fragment membership](../README.md#positive-fragment-membership) we give a sufficient condition
for [membership with successor](successor-membership.md).

This preservation theorem is adjacent to the established LTT separation
problem: Place, van Rooijen, and Zeitoun study separation by locally
threshold testable languages ([§3, Theorem 2, 2014](https://lmcs.episciences.org/1163/pdf)). That algorithmic
separation result does not give preservation into predicate-positive FO²
under same-length pointwise label inclusion.

**Theorem.** Every monotone locally threshold testable language has a
predicate-positive two-variable definition with order, successor and
their structural complements. Thus a disjoint pair with upward lower
and downward upper language is always positively separable if either
one is locally threshold testable. The other language need not be regular.

Use the following version of local threshold testability. For some
$`r,k\ge1`$, membership is determined by the counts of individual letters
in the padded window word $`D_r(w)`$, each count truncated at $`k`$.
This includes the usual tests of fixed bounded prefixes and suffixes
and threshold counts of factors of bounded length. Take $`r`$ larger than
all the prescribed lengths, and read a factor at its first position.
An exact short-word exception is visible in the padding pattern.
Each threshold count on windows is an ordinary order-only two-variable
strict chain test of rank at most $`k`$.

By the membership theorem it suffices to verify both [bounded tests](successor-membership.md#a-bounded-test).
We verify the first. The second follows by reversing inclusion, or
by applying the first to the language obtained by complementing both
the bits and the membership decision. This transformation preserves the
hypotheses and, using the corresponding transported automaton, the test
parameters.

Use the first test's notation $`U=P_0 I u J P_1`$, $`Z=P_0 I z J P_1`$,
$`A,B,D,g,Q,V`$. Suppose $`U`$ is accepted and $`Z`$ rejected. We will
produce two words with equal truncated window counts, one above a
modified accepted word and the other below a modified rejected word.

## A sequence of loops

Use the same chunk construction as in the necessity proof of the
bounded tests. Cut the last $`B`$ windows of $`I`$, all of $`u`$, and the
first $`B`$ of $`J`$ into consecutive chunks of lengths between $`B`$ and
$`2B-1`$. There are at least two. Choose an $`A`$-walk above each adjacent
pair of chunks. For every chunk choose two cuts at which the actual
walk vertex, the vertices in both chosen lifts (one at the two extreme
chunks) and the state reached on the prefix of $`U`$ in $`Q`$ agree. This
means agreement between cuts separately in each component. Use only
the initial $`B`$ edges in the first chunk and the final $`B`$ edges in
the last. The same pigeonhole bound $`B`$ as in that proof suffices.

In chunk $`i`$ the two cuts enclose a nonempty actual loop $`L_i`$, and
the incident lifts give loops $`B_i,C_i`$ over $`A`$ from the preceding
and following chunk pairs, respectively. Put $`B_1=L_1`$ and $`C_t=L_t`$
where $`t`$ is the number of chunks. These are over $`A`$ by the choice
of cuts. Write $`E_i`$ for the actual path between $`L_i`$ and $`L_{i+1}`$,
and $`F_i`$ for its lift in the chosen walk on this chunk pair. Thus

```math
B_i\ge L_i\le C_i,\qquad E_i\le F_i,
 \qquad C_i F_i B_{i+1}\text{ is a walk over }A .
```

All comparisons use whole windows and preserve length. Let $`P,S`$ be
the initial and final outside portions of $`U`$, leaving precisely
$`L_1 E_1 L_2\cdots E_{t-1} L_t`$ between them. Both outside portions
still have at least $`k`$ complete passes over $`A`$ in their guards,
because the cuts used at most $`B`$ letters at either end of the chunk
sequence. In the notation below an edge string inside a construction
of an underlying word always means the string of its **center letters**.
In particular a displayed concatenation that is not a walk still
denotes a well-defined underlying word.

## Saturating both kinds of transition

Choose $`N\ge2r+1`$. Write $`b_i=B_i^N`$, $`c_i=C_i^N`$, $`l_i=L_i^N`$.
Starting from $`U`$, repeat each actual loop enough times to occupy
the length of

```math
(b_i l_i c_i l_i)^k b_i l_i c_i .
```

These are repetitions of $`L_i`$ to $`N(4k+3)`$ copies. The repeats are
loops at the recorded vertices and automaton states, so the encoding
remains valid and accepted. Now at the level of center letters use the
displayed expression in place of those copies, and $`F_i`$ in place of
$`E_i`$. Keep $`P,S`$. The resulting underlying word $`x`$ is above the
accepted one, so is accepted by monotonicity.

For each $`i`$ choose an $`A`$-walk $`W_i`$ from the base of $`B_i`$ to
the base of $`C_i`$, by strong connectivity. Use instead the expression

```math
(b_i l_i b_i)^k\ W_i\ (c_i l_i c_i)^k
```

with the same $`P,S`$ and the same intervening $`F_i`$, giving an
underlying word $`y`$. Raise every $`l_i`$ in its left group to $`b_i`$
and every $`l_i`$ in its right group to $`c_i`$. This is a valid original
window walk with the prescribed exterior and only $`A`$ in the changed
part. Each neighboring pair of loop groups joins using $`F_i`$ at
the required vertices. Also $`B_1=L_1`$ and $`C_t=L_t`$ give the joins
to the exterior. The window counts after raising agree with those
of $`Z`$ up to threshold $`k`$. The exterior and the corresponding
pieces of the original guards are unchanged, every interior window
is in $`A`$, and each edge in $`A`$ already has count at least $`k`$.
Thus the raised word is rejected. By monotonicity $`y`$ is rejected too.

## Checking the window counts

The factors $`l_i`$ have a neighboring block on either side, each one
of $`b_i,c_i`$. All three blocks have length at least $`2r+1`$. In
both constructions all four ordered adjacencies

```math
b_i l_i,\quad l_i b_i,\quad c_i l_i,\quad l_i c_i
```

occur at least $`k`$ times for every $`i`$. No radius-$`r`$ window can
cross both boundaries of a single $`l_i`$ or meet two different $`l_i`$
blocks. Thus every window meeting any $`l_i`$ is either wholly inside
one, or at a fixed displacement from one of the four displayed
adjacencies. It occurs in both words at least $`k`$ times.

For all other positions, the windows in the exteriors $`P,S`$ are the
prescribed ones in both words. Every remaining window is in $`A`$.
Between the distinguished $`l_i`$ blocks the displayed expressions
follow actual $`A`$-walks including all connectors $`F_i`$ and $`W_i`$.
No exterior window can meet a distinguished block because the first
and last loop groups have buffers of length at least $`2r+1`$. Thus
the guards still supply at least $`k`$ copies of each $`A`$-edge. This
proves equality of all truncated counts in $`D_r(x)`$ and $`D_r(y)`$,
contradicting opposite membership. Both bounded tests follow.

If the upper input is downward and locally threshold testable, its
complement is upward and locally threshold testable. Taking that
complement as separator, or the upward lower language itself in
the other case, proves the separation assertion.

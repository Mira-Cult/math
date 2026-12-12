# Order-only rank in terms of automaton size

Use the finite words of [order-only preservation](../README.md#order-only-preservation) over a
fixed nonempty finite predicate set $`P`$, with $`s=2^{|P|}`$ letters.
Rank means the least quantifier rank of a defining two-variable
sentence with order alone, in the stated fragment.

**Theorem.** Among languages of deterministic automata with at
most $`n`$ states, the largest finite ordinary rank is $`\Theta_s(n)`$.
Among languages of nondeterministic automata with at most $`n`$
states, the largest finite ordinary rank and the largest finite
positive rank are both $`2^{\Theta_s(n)}`$. The lower bounds hold
on monotone languages.

## Linear ordinary rank from deterministic states

Take a complete deterministic automaton with $`n`$ states. Write
$`M_w`$ for its zero-one transition matrix on $`w`$, acting on rows
on the right. Let $`\lambda`$ be the row of the initial state and
$`\gamma`$ the column indicating final states. Work over the rationals.
The acceptance indicator is $`\lambda M_w\gamma`$.

For each nonempty subalphabet $`A`$, let $`\mathcal B`$ be the
set of passes, words over $`A`$ containing every letter of $`A`$.
With $`\Sigma`$ the full alphabet, define spaces

```math
\begin{aligned}
 V_i &= \operatorname{span}\{\lambda M_x:x\in\Sigma^*\mathcal B^i\},\\
 W_i &= \operatorname{span}\{M_y\gamma:y\in\mathcal B^i\Sigma^*\}.
\end{aligned}
```

Both decrease with $`i`$. In the first chain the next space
is spanned by $`V_i M_b`$ for $`b\in\mathcal B`$, in the second
by $`M_b W_i`$ for $`b\in\mathcal B`$. Equality at any step
therefore persists. Each ambient dimension is $`n`$, so both
chains have stabilized at index $`n`$.

Suppose the language has ordinary rank at most $`q`$, taking
$`q\ge n`$. For every $`u,v\in A^*`$ the
[middle-factor and concatenation lemmas](separation.md#approximating-ordinary-rank-equivalence)
give

```math
V_q (M_u-M_v) W_q=0 .
```

Indeed for the indicated generators one may freely replace
$`u`$ by $`v`$ between $`q`$ passes on either side. Bilinearity
extends the equality to the spans. It follows that

```math
V_n (M_u-M_v) W_n=0 .
```

Thus arbitrary middle replacement between $`n`$ passes preserves
acceptance, for every nonempty $`A`$ and arbitrary context.

Apply the [relation $`H_{n,\Sigma}`$](separation.md#approximating-ordinary-rank-equivalence).
Every pair in this relation preserves acceptance in every
common context. In its first alternative this follows by
induction on proper subalphabets and successive changes of
the recursive factors. In the second alternative first make
all recursive changes in the two guards by the same induction.
Each resulting guard has at least $`n`$ passes. Now use the
middle replacement just proved. The empty alphabet starts
the induction with two empty words.

The rank estimate for $`H`$ gives ordinary rank at most

```math
n s(s+1)+s .
```

Indeed ordinary agreement at this rank implies membership
of the pair in $`H_{n,\Sigma}`$ and hence equal outcomes, so
a finite union of the accepting rank classes suffices.
In the other direction, a threshold on length at $`n-1`$
uses $`n`$ states and has rank $`\Omega(n)`$ by the middle-factor
lemma on words of a single repeated letter.

By the [fixed-alphabet rank estimate](alphabet-upper.md),
the positive rank of a monotone language in the theorem is
at most $`O_s(n^{2s-1})`$ on deterministic input. Passing to
subsets gives both exponential upper bounds for
nondeterministic automata.

## A counter with a short nondeterministic error test

For $`t\ge1`$ write $`W_t`$ for the word on $`0,1,\mathtt d`$ consisting
of the $`t`$-bit binary representations of
$`0,1,\ldots,2^t-1`$, least significant bit first, separated
by single occurrences of $`\mathtt d`$, with no final separator.
Let $`J`$ consist of its prefixes. We claim that the complement
of $`J`$ has a nondeterministic automaton with $`O(t)`$ states.

Use a union of the following error checks.

* Check the pattern of $`t`$ data bits and one separator in
  succession, allowing any truncated last part. Check also
  that all bits present in the initial row are zero.
* Detect a separator immediately after a row of all ones.
* Guess a bit in a row, tracking by one flag whether every
  preceding bit in that row is one. The corresponding bit
  in the next row must be the guessed bit flipped exactly
  when the flag is true. Detect a different bit $`t+1`$
  positions later, using a counter and the predicted bit.
  If there is no such position this branch does not accept.

The first check uses a column counter, the second a flag.
The third counts only after the guess and uses no column
index at the same time. The size bound is therefore linear.
On a word with no error the first row agrees with zero and
each subsequent row agrees, wherever present, with ordinary
binary increment. No separator can follow the final value.
These are precisely the prefixes of $`W_t`$.

## Exponential rank on positive languages

Use the [monotone binary parser](order-complexity.md#a-monotone-binary-parser)
with this $`J`$ and empty $`H`$. The three data symbols and a
delimiter have one slot each in a four-bit block. Write $`c`$
for the resulting one-hot data encoding. The language is
recognized by an $`O(t)`$-state nondeterministic automaton.
It is positive two-variable definable since it is monotone
and determined by a bounded initial segment.

Consider

```math
c(W_t)\,0000\,c(W_t),\qquad
              c(W_t)\,1100\,c(W_t).
```

The first word is rejected and the second accepted. Both
outer parts are products of $`|W_t|`$ passes on the binary
alphabet, since every block has both a zero and a one.
The middle-factor lemma gives agreement through ordinary
rank

```math
|W_t|=(t+1)2^t-1 .
```

This proves the exponential lower bound in both fragments
with one predicate. Ignore extra predicates and specialize
them to false in any proposed definition to obtain the
same lower bounds for every fixed nonempty $`P`$. $`\square`$

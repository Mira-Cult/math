# A first-error rule for words with successor

The [paper](../paper/paper.pdf) proves a monotone language separation result in the signature with order, successor, and the complement of successor. Words are finite, including the empty word. Positive formulas use the two variable names with arbitrary reuse, and no negated unary predicate atoms.

**Theorem.** There is a monotone language over one unary predicate that is definable in ordinary two-variable first-order logic but has no predicate-positive first-order definition, even with an unrestricted number of variables.

## Three predicates

The construction starts over the three-element predicate set $`\mathbb Z/3\mathbb Z`$. It treats adjacent labels as directed edges and assigns each a local error in $`\{-1,0,+1\}`$. A word is accepted when either it contains a full label, has an immediate defective double-letter edge, or passes local consistency checks and its first nonzero error is $`-1`$. The order test for the first error is expressed in ordinary $`\mathrm{FO}^2`$ by reusing its two variable names. The proof of monotonicity checks the effect of adding one predicate bit at one position.

For each $`n≥1`$, the accepted word $`(S_0S_1S_2)^n`$ and rejected word $`(D_0D_1D_2)^nD_0D_1`$ have labels arranged so that every positive sentence true on the first transfers to the second once the first word is long enough for the sentence's rank. This follows from a one-sided positive game that maintains endpoint offsets $`0`$ and $`2`$ in a mixed interval.

## Positive formulas cannot distinguish the witnesses in the required direction

More generally, if words of lengths $`N`$ and $`N+h`$ satisfy $`u[x]⊆v[x]`$ and $`u[x]⊆v[x+h]`$ for every position of the shorter word, then every positive sentence of rank $`k`$ transfers from $`u`$ to $`v`$ whenever $`N`$ exceeds the recursively defined buffer $`d_0=2`$, $`d_r=2d_{r-1}+h`$. The game preserves order, equality, successor, nonsuccessor, and positive predicate atoms. Taking arbitrarily long witnesses rules out every positive sentence.

## Reducing to a single predicate

Each three-predicate letter is encoded in an eleven-position block with a four-one delimiter. Fixed successor shifts test the block format and recover the three data bits. Adding a bit to a valid accepted code either triggers a designated error acceptance condition or increases a data label while preserving the code. The long-witness transfer survives the encoding, giving the one-predicate theorem. The complete formulas and verification of each condition are in the [paper](../paper/paper.pdf).

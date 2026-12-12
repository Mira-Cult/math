# Existence of a Lyndon interpolant with successor

[Order alone](interpolation.md) admits such interpolants for all
valid implications between two-variable sentences on words. The
[separation reduction](undecidable-separation.md) gives an undecidable
existence problem in the expanded signature.

Work on finite words with order, successor and structural complements.
Given an implication $`\varphi\Rightarrow\psi`$ valid on all words
over the union of the vocabularies, ask whether there is a two-variable
sentence $`\eta`$ such that $`\varphi\Rightarrow\eta\Rightarrow\psi`$
and every signed unary literal of $`\eta`$ occurs with the same sign
in both input sentences, all in negation normal form.

**Corollary.** Existence of such an interpolant is complete for
the recursively enumerable languages under computable many-one
reductions, even when both inputs are ordinary two-variable
sentences of rank at most two, the consequent is fixed, and the
only common predicate $`p`$ occurs only positively in both sentences.

**Proof.** Use the hard binary pairs $`X,Y`$ from the [machine
reduction](undecidable-separation.md#fixing-either-input), with $`Y`$ fixed. Neither language contains the empty word, and there
are no $`x\in X,y\in Y`$ with $`x\preceq y`$. Give the two automata
without silent moves disjoint sets of private unary predicates,
one predicate per transition. On each side the private predicates
are to describe an accepting run on some word of the same length.
Assert nonemptiness, exactly one transition per position, the correct
initial and final states at the first and last positions, and agreement
of the incoming and outgoing states at successive positions.
All these tests use ordinary two-variable sentences of rank at most
two. For example, being first uses one quantifier inside the quantifier
over positions.

In $`\varphi`$ assert these conditions for $`X`$ and require $`p`$ at every
position where the chosen transition reads a one. In a sentence
$`\theta`$ assert them for $`Y`$ and require $`\neg p`$ at every position
where the chosen transition reads a zero. Put $`\psi=\neg\theta`$
in negation normal form. The projections to $`p`$ of the models of
$`\varphi,\theta`$ are exactly $`\mathord{\uparrow}X`$ and
$`\mathord{\downarrow}Y`$. They are disjoint, so the implication is
valid. The only common signed unary literal is positive $`p`$.
Consequently a permitted interpolant is precisely a positive
two-variable separator of the two projections, equivalently of
$`X,Y`$ by monotonicity. This proves hardness. Enumerate the allowed
sentences and check the two implications by regular-language tests
to obtain recursive enumerability. $`\square`$

## A fixed vocabulary

The rank bound here permits the number of private predicates in
the antecedent to vary. An alternative strengthening fixes even the
vocabulary if ranks may vary. One private bit track per side suffices.
For a deterministic automaton with state set $`Q`$ let
$`d\ge1`$ satisfy $`2^d\ge |Q|`$ and use blocks of $`L=4+2d`$ positions.
On the private track each full block is $`1110`$ followed by the
$`d`$ state bits interleaved with zeros, encoding the state at entry
to that block. The final short tail has only zeros. A block start
is detected by $`111`$. Ordinary unary fixed shifts verify that the
first block starts at the first position if the length is at least
$`L`$, that the first state is initial, and that each block has valid
format followed by a new block or a short zero tail. If the total
length is less than $`L`$, use only the short tail.

At a block start check that one of the finitely many length-$`L`$
words taking the stored entry state to the next stored entry state
obeys the appropriate one-sided bit requirements on $`p`$. At the last
block include the tail in the checked word and require an accepting
final state. For a word shorter than a block perform the same bounded
test from the initial state at the first position. Handle emptiness
as before. Each case uses only finitely many unary fixed shifts,
with ordinary signs for the private track and the appropriate single
sign for $`p`$. The projections therefore stay the same. The consequent
can still be fixed since only its own automaton determines its block
length.

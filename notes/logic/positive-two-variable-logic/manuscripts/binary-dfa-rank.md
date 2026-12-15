# Sharp positive rank for binary deterministic automata

For the order-only case of [order-only preservation](../README.md#order-only-preservation)
with one predicate, the largest finite positive two-variable
rank on deterministic automata with at most $`n`$ states is
$`\Theta(n^2)`$.

## A product cover with at most one mark per lost state

Use the minimal complete deterministic automaton of an ordinary
two-variable language. Write $`p w`$ for the state after reading
$`w`$ from $`p`$. In a strong component $`C`$, let $`A`$ be the alphabet
of transitions internal to $`C`$. Then every $`a\in A`$ stays inside
$`C`$ from **every** state of $`C`$.

Indeed if $`A`$ is nonempty, for any $`p\in C`$ choose a closed
walk $`E`$ from $`p`$ covering all of $`A`$. For an ordinary defining
rank $`q\ge1`$, compare $`E^q E^q`$ with $`E^q a E^q`$ in any left
context reaching $`p`$ and any common right context. The
[middle-factor lemma](separation.md#approximating-ordinary-rank-equivalence)
and concatenation give equal outcomes. Minimality thus gives
$`p a E^q=p`$, proving the assertion.

Every word $`W`$ over $`A`$ covering $`A`$ has a power sending all
of $`C`$ to one state. With $`p,E`$ as before, for each $`r\in C`$
take a word $`u`$ over $`A`$ from $`p`$ to $`r`$. Apply the same lemma
to $`E^q W^q`$ and $`E^q u W^q`$. It gives $`pW^q=rW^q`$.
Also, powers of any individual letter eventually stabilize,
by comparing $`a^{2q}`$ with $`a^{2q+1}`$ in arbitrary contexts.
Both properties pass to quotients of the automaton on $`C`$
restricted to $`A`$. If $`A`$ is empty then $`|C|=1`$.

Consider such a component or quotient with $`h`$ states.
For any initial state and any given word on $`A`$ we construct
a product

```math
A_0^* a_1 A_1^*\cdots a_m A_m^*
```

containing that word, with $`A_i\subseteq A`$, $`m\le h-1`$,
all of whose words lead from the initial state to the same
final state as the given word. If $`h=1`$, use $`A^*`$.

For $`h>1`$ consider the graph of ordered pairs of distinct
states with edges from simultaneous reading of a letter
whenever the endpoints remain distinct. Every directed cycle
is stationary. Indeed a cycle word covering $`A`$ would fix
two distinct states, contradicting synchronization by a power.
Since $`|A|\le2`$, any remaining cycle uses just one letter,
whose powers stabilize. Take a sink pair $`(x,y)`$ after
discarding self-loops. Every letter either fixes both states
or maps them to the same state. Hence merging just $`x,y`$
gives a deterministic quotient with $`h-1`$ states.

If the given word ends outside the merged class, the product
from induction on the quotient already works. Otherwise let
$`B`$ consist of letters fixing both $`x`$ and $`y`$. Consider the
last step of the run other than a step from $`\{x,y\}`$ on
a letter of $`B`$. If no such step exists, use $`B^*`$. Otherwise
mark its letter and apply induction to the prefix strictly
before it in the quotient. Every prefix in the resulting
product reaches the same quotient state. If that state is a
singleton, the marked letter gives precisely the original
next state. If it is the merged state, the letter is outside
$`B`$ and maps both representatives to that same next state.
This state belongs to $`\{x,y\}`$, since the run ends there
and every later step fixes both. Append $`B^*`$ after the
marked letter. This gives the required product with at most
$`(h-2)+1`$ marks.

Along a full run use this construction separately on each
maximal portion inside one component and mark each transition
to a different component. Components cannot recur after an
exit. The number of marks is at most the sum of the visited
component sizes minus one, hence at most $`n-1`$. Every product
preserves the outcome. Only finitely many such products exist.
Thus for a monotone language the covers of the language and
its complement separate positively at rank at most
$`(n-1)^2+1`$ by the [product lemma](order.md#separating-two-products).

## A fixed regular factor and a linear counter

Take $`t\ge2`$ and $`d=k=4t+1`$ in the
[binary product witnesses](binary-product.md).
With blocks $`C=11000`$ and $`E=11100`$, the lower word $`u`$
has the two end blocks $`E`$ separated by $`d-1`$ copies of $`C`$,
and the upper word $`v`$ has $`d+k+1`$ alternating blocks
$`E,C,E,\ldots,E`$. In both words remove the final two zeros
of the last block and add the indicated exterior zero padding.
Put $`N`$ equal to the number of ones in $`v`$, so $`N=O(t)`$.

Accept if there are more than $`N`$ ones or if some contiguous
factor lies pointwise above a member of

```math
E(CC)^*111 .
```

The second test is fixed and regular. One may guess the factor
and the letters below it in a fixed finite automaton, then
determinize once. With the counter capped at $`N+1`$ the whole
deterministic automaton uses $`O(t)`$ states.

The language is monotone and ordinary two-variable definable.
Under the cap, any matching pattern uses at most $`N`$ ones.
Each starts and ends in a one and has consecutive required
ones at distances at most five. For every possible pattern
and increasing list of ordinals among the first $`N`$ ones,
test those exact distances between the chosen occurrences,
as in the [bounded-ordinal test](binary-lower.md#the-language).
Each occurrence is identified by counting earlier ones,
and a distance lower bound uses nested strict moves from
the later occurrence to the earlier. Ordinary negation
gives exact distances. These tests and the cap use only
two variable names. Thus the language has finite positive
rank by [preservation](order.md).

The lower word matches because $`d-1`$ is even. The upper word
has no two triples of ones at distance congruent to five
modulo ten, whereas the first and last triples of any pattern
require such a distance. Hence it is rejected. The
[response intervals](binary-product.md#response-intervals)
give positive rank greater than $`t\lfloor d/2\rfloor=2t^2`$
for any sentence accepting $`u`$ and rejecting $`v`$. This proves
the matching lower bound. $`\square`$

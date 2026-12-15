# A full exchange with a prescribed first subset in split matroids

This is a refinement of [Gabow's two-block problem](../README.md#the-open-problem).
[Source keys and exact versions](../references.md#prescribed-and-composite-exchanges)
are shared across the structural results.

**Theorem.** For any pair of bases $`A,B`$ of a finite split matroid
and any $`X\subseteq A`$, the two-block Gabow orderings can be chosen with
the first $`|X|`$ occurrences on the $`A`$ side exactly $`X`$, in some order.
Thus the serial symmetric exchange requested by Kotlar and Ziv
[KZ, Definition 2.1(ii) and Conjecture 3.2] extends to a full exchange.
Only the set of first occurrences on one side is prescribed. The order
within it and its partners are chosen by the construction.

## Proof

Contract $`A\cap B`$, restrict to the remaining occurrences and use
[BS, Proposition 4(a)] for minor closure. To lift a solution, exchange
each pair of common occurrences with each other, placing those from $`X`$
before the other exchanges and the rest at the end. This leaves both
underlying bases unchanged at each such step. For a direct sum, concatenate
the prescribed prefixes of the components, then concatenate their suffixes.
It therefore suffices to work in a connected split matroid with ground set
$`A\sqcup B`$.

Use one fixed non-redundant elementary split presentation, available by
[BS, §2, (H1)–(H4) and Proposition 5]. Its bases are the $`r`$-sets
$`F`$ with $`|F\cap H_i|\le r_i`$ for all hyperedges $`H_i`$, and
$`|H_i\cap H_j|\le r_i+r_j-r`$ for distinct hyperedges.
Call $`F`$ tight on $`H_i`$ if equality holds in its $`i`$th bound.
An $`r`$-set tight on one hyperedge is a basis, since
$`|F\cap H_j|\le r-r_i+|H_i\cap H_j|\le r_j`$.
If it is tight on two distinct hyperedges, then equality forces
$`H_i\cap H_j\subseteq F\subseteq H_i\cup H_j`$
[BS, Lemma 6]. Thus any $`b\in B`$ belongs to at most one
hyperedge tight on $`A`$ and misses at most one hyperedge tight on $`B`$.

For $`X\subseteq A`$ and $`Y\subseteq B`$ of the same size put
$`C=A-X+Y`$, $`D=B-Y+X`$. Call $`(X,Y)`$ feasible when $`C,D`$ are bases,
and serial when the indicated exchanges can be made one pair at a time
with each of $`X\cup Y`$ used once. The complementary choice
$`(A-X,B-Y)`$ is feasible exactly when $`(X,Y)`$ is, as its endpoints
are $`(D,C)`$. If both choices are serial, start by exchanging $`X,Y`$.
Then follow the other sequence in reverse order with the basis labels
interchanged. This goes from $`(C,D)`$ to $`(B,A)`$ and uses precisely
the remaining elements.

We use the following obstruction from [BS, proof of Theorem 7, Claims
8–11, pp. 7–10], also summarized in [BMS-W, proof of Theorem 2,
p. 7, properties (a)–(c)]. Suppose $`(X,Y)`$ is feasible but not serial.
At the end $`(A',B')`$ of a longest sequence of exchanges using distinct
members of $`X`$ against distinct members of $`Y`$, there are four distinct
hyperedges, relabeled $`H_1,H_2,H_3,H_4`$, with the following properties.

1. $`A,A',C`$ are tight on $`H_1,H_3`$ and $`B,B',D`$ are tight on $`H_2,H_4`$.
2. Every member of $`X\cup Y`$ lies in
   $`W=(H_1\triangle H_3)\cap(H_2\triangle H_4)`$.
   Write $`ij`$ for the type of a point in exactly $`H_i,H_j`$
   among these four.
3. The unexchanged members of $`X`$ are $`a_1,\ldots,a_t`$ of type $`12`$
   and $`c_1,\ldots,c_t`$ of type $`34`$. Those of $`Y`$ are
   $`b_1,\ldots,b_t`$ of type $`14`$ and $`d_1,\ldots,d_t`$ of type $`23`$,
   with $`t\ge1`$.

Indeed here the initial and target pairs in [BS] are $`(A,B)`$ and $`(C,D)`$.
They are compatible and each consists of disjoint bases. Their movable
sets are $`A\cap D=X`$ and $`B\cap C=Y`$. Claims 8 and 9 give the tight
hyperedges and the types of the remaining elements. The lengthening
alternative of Claim 10 is impossible by maximal length, so each earlier
pair was in $`W`$ with matching types. Claim 11 gives the endpoint
tightness and the equal positive multiplicities in item 3. In particular
the obstruction applies twice below in the *same presentation*.

We show that when $`(X,Y)`$ is feasible but not serial we can replace
$`Y`$ by $`Y'`$ such that both $`(X,Y')`$ and $`(A-X,B-Y')`$ are serial.

First suppose $`B\subseteq W`$. For odd $`i\in\{1,3\}`$ let $`i'`$ be the
other odd index. For even $`j\in\{2,4\}`$,
```math
 |B\cap H_i\cap H_j|
 =r_j-|B\cap H_{i'}\cap H_j|
 \ge r-r_{i'}=|A-H_{i'}|\ge |X\cap H_i\cap H_j|.
```
Match $`X`$ injectively into $`B`$ by type and let $`Y'`$ be its image.
These exchanges in any order preserve all four tightness conditions on
the two sets and are therefore valid. If the complementary choice were
not serial, its obstruction would have two hyperedges tight on both
$`A`$ and $`D'=B-Y'+X`$. Take $`y\in Y-Y'`$, which exists since the
original choice was not serial. This element moves in the complementary
choice, so one of those two hyperedges contains $`y`$. Uniqueness forces
it to be the odd $`H_i`$ containing $`y`$. But $`D'`$ has the same four
counts as $`B`$, and $`B`$ is not tight on $`H_i`$. Indeed $`A`$ is tight
on $`H_i`$ and $`X`$ contains a point of $`H_i`$ also in an even hyperedge
tight on $`B`$. If $`B`$ were tight on both it would contain their
intersection, contrary to disjointness.

Now suppose $`z\in B-W`$. It is unused, by item 2. It belongs to at least
one even hyperedge and at most one odd hyperedge by [BS, Lemma 6(b)].
Simultaneously interchanging $`1,3`$ and $`2,4`$ if necessary preserves the
type lists up to reordering, so the type of $`z`$ is either $`2`$ alone or
one of $`24,234`$. Set $`Y'=Y-d_t+z`$. The following exchanges adapt
the final construction of [BS, proof of Theorem 7, pp. 11–12] by
stopping before $`z`$ would be used again.

* If $`z`$ has type $`2`$, for $`i=1,\ldots,t`$ exchange $`a_i`$ with $`d_{i-1}`$
  and then $`c_i`$ with $`b_i`$, where $`d_0=z`$. Starting at $`(A',B')`$,
  the second set stays tight on both even hyperedges. The first stays
  tight on $`H_3`$ after odd steps and on $`H_1`$ after even steps.
* If $`z`$ has type $`24`$ or $`234`$, for $`i=1,\ldots,t`$ exchange $`c_i`$
  with $`d_{i-1}`$ and then $`a_i`$ with $`b_i`$, again with $`d_0=z`$.
  The first set stays tight on $`H_1`$. The second is tight on $`H_4`$
  after odd steps and on $`H_2`$ after even steps.

This proves seriality of $`(X,Y')`$ in either case. Write
$`C'=A-X+Y'`$, $`D'=B-Y'+X`$.
Suppose the complementary choice fails. Its obstruction now has
$`d_t\in B-Y'`$ among its movable elements. Since $`d_t`$ belongs to
$`H_3`$ and misses $`H_4`$, uniqueness at the initial pair forces
$`H_3`$ among its two hyperedges tight on $`A,D'`$ and $`H_4`$ among its two
tight on $`B,C'`$. The counts of $`X`$ and $`Y`$ in each hyperedge agree
by item 1. Changing $`Y`$ to $`Y'`$ changes each such count by at most one.
Consequently
```math
 r_3-|B\cap H_3|\le1,\qquad r_4-|A\cap H_4|\le1 .
```
With $`I=H_3\cap H_4`$ and $`U=H_3\cup H_4`$, the split inequality,
using tightness of $`B`$ on $`H_4`$ and $`A`$ on $`H_3`$, gives
```math
 |A\cap I|+|B-U|\le r_3-|B\cap H_3|,\qquad
 |B\cap I|+|A-U|\le r_4-|A\cap H_4|.
```
For example the first follows by subtracting $`|B\cap I|`$ from
$`|I|\le r_3+r_4-r`$. Since $`c_1\in X\cap I`$ and $`a_1\in A-U`$,
we get $`A\cap I=\{c_1\}`$ and $`B\cap I=\varnothing`$. No element
of $`(A-X)\cup(B-Y')`$ lies in $`I`$. This contradicts item 3 for
the complementary obstruction, which has a movable element in every
intersection of one odd and one even hyperedge of that obstruction.

Finally, for prescribed $`X`$, choose some feasible $`Y`$ by the multiple
symmetric exchange lemma [KZ, Lemma 3.1], taking the empty or whole set
directly at the endpoints. If either choice fails seriality apply the
replacement just proved to that choice. Even if we repair the complement
first, taking its complement again gives a pair with the original
prescribed first set $`X`$. The concatenation above proves the theorem.

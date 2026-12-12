# A pair inequality with one upward input

[Back to the collection overview](../README.md)


Take nonempty finite union-closed families $`A,B`$ on the same
finite nonempty ground $`V`$.
Write $`A\vee B=\{x\cup y:x\in A,\ y\in B\}`$, and use logarithms in
bits. For the uniform row of a family $`C`$ write $`p_i^C`$ for its inclusion
probabilities and $`e_i^C`$ for the conditional entropies of the bits,
given earlier bits in a specified order. Thus $`\sum e_i^C=\log|C|`$.

**Proposition.** Suppose $`A`$ is upward on its own union $`U`$.
No such hypothesis is made on $`B`$. There are orders such that
```math
\log|A\vee B|\ \ge\
 \sum_{i\in V}\big[(1-p_i^B)e_i^A+(1-p_i^A)e_i^B\big].      \tag{1}
```
More precisely read $`A`$ by repeatedly choosing a remaining point
of $`U`$ of largest current conditional entropy, then read $`V\setminus U`$.
Read $`B`$ in the reverse order. The coefficient $`1-p_i^A`$ for $`i\in U`$
in (1) may even be replaced by $`e_i^A/2`$.

There is also an averaged version. Take independent random $`A,B`$
with $`A`$ almost surely upward on the **same** $`U`$. Then (1) holds
in expectation with orders fixed across realizations, choosing the
largest **expected** current conditional entropy at each step.
Consequently
```math
\mathbb E\log|A\vee B|\ \ge\
 (1-a_B)\mathbb E\log|A|+(1-a_A)\mathbb E\log|B|,
 \qquad a_C=\max_i\mathbb E p_i^C.                         \tag{2}
```
The two-upward result in [the random-family setting](upward-pressure.md)
allows varying unions. The restriction to a common $`U`$ in (2) is used
to handle the unrestricted $`B`$. These bounds leave the
[general pair question](random-families.md) open.

## One distribution for a chain of projections

For a union-closed family $`B`$ on $`V`$ let $`\uparrow B`$ consist of
all subsets of $`V`$ containing some row of $`B`$. Fix any order of $`V`$.
There is a law of $`Y`$ on $`\uparrow B`$ such that, simultaneously for
every prefix $`S`$ of this order and $`X`$ uniform on $`B`$,
```math
H(Y_S)\ge\sum_{i\in S}(1-p_i^B)+\tfrac12 H(X_S\mid X_{V\setminus S}). \tag{3}
```
At $`S=V`$ this gives the familiar interval argument for Reimer's
average size bound with $`\log|\uparrow B|`$ in place of $`|V|`$ on
the upper side.

We recall the rising operation used by Reimer, see
[Rodaro12](../references.md), §3, Corollary 1 and Proposition 2.
For $`z\in\uparrow B`$ let $`\pi(z)`$ be the largest member of $`B`$
contained in $`z`$, which exists by union closure. For $`x\in B`$ let
$`R(x)`$ be the lexicographically largest $`z`$ with $`\pi(z)=x`$,
preferring ones in our order. The intervals $`[x,R(x)]`$ are disjoint
since every point of such an interval has projection $`x`$.

For completeness, $`R`$ is computed by visiting the coordinates in order.
At each step replace each current row $`z`$ by $`z+i`$ if it is absent
from the current family, and keep $`z`$ otherwise.
Indeed after a prefix the current row from $`x`$ is the lexicographically
largest $`z`$ with $`\pi(z)=x`$ and agreeing with $`x`$ off that prefix.
Inductively, consider a row $`z`$ missing the next bit $`i`$.
If $`\pi(z+i)=x`$ the extension is unoccupied by injectivity and the
inductive property. Otherwise let $`b=\pi(z+i)`$, so $`b\supseteq x+i`$
and $`b`$ agrees with $`z+i`$ outside the processed prefix. The current
row from $`b`$ must be $`z+i`$. If it were larger lexicographically,
take the first differing prefix bit $`j`$, inserted in the larger row.
The union of $`x`$, the earlier ones of $`z`$ and $`j`$ would have projection
$`x`$, by maximality of $`b`$ in its larger row and $`j\notin b`$.
Indeed any new member first enabled by $`j`$ would have to contain $`j`$.
This contradicts the prefix maximality for $`x`$. Thus the extension is
occupied exactly when it is forbidden by the projection test, proving
the induction. The operation makes the family upward at the bit being
visited and preserves this property at earlier bits. The latter follows
because the new two slices are the intersection and the union of the
old slices.

Given $`X`$, take $`Y`$ uniform on $`[X,R(X)]`$. Conditional on $`X_{V\setminus S}`$,
the rising steps through $`S`$ act only on the corresponding fibre,
which is union-closed. Hence the intervals restricted to $`S`$ are
disjoint there and $`R(X)_S`$ is uniform on an upward family with the
same size as the fibre. For any uniform row $`Z`$ of an upward family
on $`S`$, every conditional inclusion probability given earlier bits
is at least half by insertion. Thus $`H(Z)\ge2\mathbb E|S\setminus Z|`$
by the binary entropy chord. Applying this within each fibre gives
```math
\begin{aligned}
 H(Y_S)&\ge H(Y_S\mid X_{V\setminus S})\\
 &= H(X_S\mid X_{V\setminus S})
      +\mathbb E\big[|R(X)_S|-|X_S|\big]\\
 &\ge\tfrac12 H(X_S\mid X_{V\setminus S})
      +\mathbb E|S\setminus X|.
 \end{aligned}
```
This proves (3).

## Proof of the pair bound

First take $`U=V`$ and allow both families to be random as above.
Let $`w_i=\mathbb E e_i^A`$ in the greedy order. Then the $`w_i`$ are
nonincreasing, since further conditioning cannot increase conditional
entropy. For each $`B`$ take $`Y`$ given by (3) in this order, and put
$`f_i^B=H(Y_i\mid Y_{<i})`$ for the resulting law. Summing (3) with
coefficients equal to the successive drops of $`w_i`$, including the
last drop to zero, gives
```math
\sum_i w_i f_i^B\ge\sum_i w_i(1-p_i^B+e_i^B/2).           \tag{4}
```
Here the reverse order on $`B`$ gives
$`\sum_{i\in S}e_i^B=H(X_S\mid X_{V\setminus S})`$ for prefixes $`S`$.

We have $`A\vee B=A\cap\uparrow B=A\vee(\uparrow B)`$.
Apply [the fixed-list inequality (4)](upward-pressure.md#a-fixed-list)
to $`A`$ with its uniform law and $`\uparrow B`$ with the law of $`Y`$.
For $`A`$ the conditional entropy factors there equal $`e_i^A`$, and
for $`Y`$ they are at least $`f_i^B`$ since replacing forecasts below
half by half only raises binary entropy. Therefore
```math
\mathbb E\log|A\vee B|
 \ge\mathbb E_B\sum_i w_i f_i^B
 \ge\mathbb E\sum_i e_i^A(1-p_i^B+e_i^B/2),
```
by independence and (4). The chord estimate also gives
$`e_i^A/2\ge1-p_i^A`$, proving the required bound on this ground.

For general $`U`$, fix $`B`$ and a trace $`z`$ outside $`U`$. Let $`B_z`$
be the nonempty fibre on $`U`$, and $`P(z)`$ the probability of that
trace for the uniform row of $`B`$. Then
```math
\log|A\vee B|=\log\sum_z |A\vee B_z|
 \ge H(P)+\sum_zP(z)\log |A\vee B_z|
```
by the entropy bound with probabilities proportional to the counts.
Apply the preceding result to $`A,B_z`$ and average first over $`A`$,
then over $`z`$ and $`B`$. The term $`H(P)`$ accounts for exactly the
outside entropies of $`B`$, as the reverse order reads the outside
first. Its remaining entropies and its frequencies on $`U`$ are
the corresponding fibre averages. This proves the stated result.

## Increasing prescribed laws

The same bound (2) holds for the
[prescribed-law entropy](lift-pressure.md) on its left, with
$`\mathbb E H(\rho_A),\mathbb E H(\rho_B)`$ in place of mean log sizes,
and $`a_C=\max_i\mathbb E\rho_C\{x:i\in x\}`$. Here the pairs
$`(A,\rho_A),(B,\rho_B)`$ are independent, their laws on rows are
increasing, and the common ground $`U`$ of the upward families is
unchanged. Indeed, use the [finite powers](lift-pressure.md#finite-powers)
with empirical laws dominating the respective prescriptions.
Those built from $`A`$ are still upward on the union of their copies
of $`U`$, because enlarging rows preserves all domination inequalities.
Apply (2), divide by the number of copies and pass to the limit
by the finite-power formula and convergence of the marginal laws.
All normalized log sizes are bounded by $`|V|`$, and frequencies at
each point are identical across copies by symmetry.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

# Recovering a row by testing mostly frequent points

[Back to the collection overview](../README.md)


Assume the [abundance infimum](nonattainment.md) satisfies $`c<1/2`$.
Let $`X`$ have any law on a nonempty finite union-closed family $`F`$.
Use natural logarithms and put
```math
L=\log|F|,\qquad D=L-H(X).
```
In a decision tree asking membership questions about $`X`$, let $`w_a`$
be the probability of reaching an internal node $`a`$ and $`p_a`$ the
probability there of a positive answer. Use $`h`$ for binary entropy.

**Theorem.** There are constants $`\eta_*>0`$ and $`C`$ depending only
on $`c`$ such that for any $`0\le\eta\le\eta_*`$ there is a deterministic
adaptive tree identifying $`X`$ with
```math
\boxed{\displaystyle
 \sum_{a:\ p_a\le c+\eta} w_a h(p_a)
        \le C\big(\eta L+\sqrt{DL}\big).}                    \tag{1}
```
For a uniform row, the same upper bound $`C\eta L`$ holds even for
the expected **number** of those queries.

In particular for every $`\epsilon>0`$, some $`\eta>0`$ depending only
on $`c,\epsilon`$ permits identifying a uniform row in every such
family with at least $`(1-\epsilon)L`$ entropy obtained from questions
of conditional frequency above $`c+\eta`$. This follows by the chain
rule $`\sum_a w_a h(p_a)=H(X)`$. The result gives no improvement
to the frequency at the root. It leaves
Frankl's union-closed sets conjecture open.

## A projection and a sampling rule

At each node keep the entire family of rows consistent with
observations, including rows of probability zero. Delete the
tested points. This preserves the number of rows, union closure
and remaining probabilities. Let $`\ell`$ be the current log size
and $`d`$ the current conditional entropy deficit from $`\ell`$.
The relative entropy chain rule against the uniform law on this
family shows that $`d`$ is a nonnegative supermartingale. In
particular $`\ell`$ drops in expectation by at least the amount of
entropy learned. This applies to adaptive tests with independent
random seeds as well.

There are constants $`b,\kappa>0`$, $`B\ge1`$ and $`a_0>c`$, depending
only on $`c`$, such that whenever $`\ell>0`$, $`d\le\kappa\ell`$ and the
maximum conditional frequency is at most $`a_0`$, some set of points
$`S`$ satisfies, under the current law,
```math
|S|\le B\ell,\qquad H(X_S)\ge b\ell .                       \tag{2}
```
Indeed choose $`B`$ larger and $`0<b\le1`$ smaller than the corresponding
constants in [the projection bound](record-entropy.md) for the full
set of points. If (2) failed for every $`a_0>c,\kappa>0`$, take
a sequence of failures with maximum marginal at most $`c+o(1)`$
and $`d/\ell\to0`$. A bounded subsequence of $`\ell`$ would have
$`d\to0`$, so Pinsker's inequality and [nonattainment](nonattainment.md)
exclude it, since uniform frequencies with bounded denominators
cannot approach $`c`$ from above. On the remaining sequence the
projection bound gives (2).

Fix $`c<v<1/2`$ and then $`0<u<c`$ with $`B h(u)\le b/8`$.
Use $`\delta\le1`$ and $`K`$ from [the prediction bound](feedback.md)
for $`u,v`$. Fix $`A`$ large with $`K/A\le b/(8\log2)`$. Choose $`\eta_*`$
small enough that $`c+\eta_*\le\min(v,a_0)`$ and $`A\eta_*<1`$.
Call a query frequent if its current positive probability exceeds
$`c+\eta`$.

## One part of the tree

First ask frequent questions until none remain among untested
points. Call the resulting log size $`\ell_0`$ and deficit $`d_0`$.
Stop on a singleton. If $`d_0>\kappa\ell_0`$, finish by any full
identification tree. Its conditional entropy cost is at most
$`\ell_0\le\kappa^{-1/2}\sqrt{d_0\ell_0}`$.

Otherwise choose $`S`$ by (2) with $`\ell_0`$ in place of $`\ell`$.
During this part of the tree write $`P`$ for the sum of binary
entropies of the current bit probabilities on $`S`$, using zero at
tested points. Initially $`b\ell_0\le P\le B\ell_0\log2`$.
While $`P>b\ell_0/2`$, up to a constant cutoff in rounds, use the
following rule with current deficit $`d`$,
```math
x=A\big(\eta+\sqrt{d/\ell_0}\big).
```
The case $`x=0`$ is impossible, since then $`\eta=d=0`$, and every
nonsingleton uniform family has maximum frequency strictly above $`c`$.
If $`x\ge1`$ finish identifying the row by any full tree, at entropy
cost at most $`\ell_0\le A(\eta\ell_0+\sqrt{d\ell_0})`$.

For $`0<x<1`$ execute one round.

* Take an independent $`x`$-sample of the untested points of $`S`$
  and query them.
* Make frequent queries on the whole remaining ground until none
  remains.
* Take another independent $`x`$-sample of the same points eligible
  at the start of the round. Read their bits, skipping those
  already known. Again make frequent queries until none remains.

At the start of an executed round let $`V`$ be the untested points
of $`S`$ with current probabilities in $`[u,v]`$. The other points of
$`S`$ have total binary entropy at most $`B\ell_0 h(u)\le b\ell_0/8`$.
Thus $`|V|\ge3b\ell_0/(8\log2)`$. Apply the prediction bound with
sampling rate $`x`$ on the eligible points and zero elsewhere.
All but at most
```math
K(\eta\ell+\sqrt{d\ell})/x\le b\ell_0/(8\log2)
```
points in $`V`$ have mutual information at least $`\delta`$ with
the observations of the round, since these include all the data
in that bound. All other points cannot increase their conditional
entropies in expectation. Thus the decrease in $`P`$ in conditional
expectation is at least
```math
\delta b\ell_0/(4\log2).
```
This holds as well for the round finishing identification if $`x\ge1`$.

End this part after at most $`M'`$ rounds even if the stopping test
has not yet succeeded. Telescoping the decrease gives a mean
number of executed rounds at most $`M=4B(\log2)^2/(\delta b)`$.
Thus the probability of missing the stopping level at the cutoff
is at most $`M/M'`$. Choose $`M'`$ so large that $`B(\log2)M/M'\le b/4`$.
Since $`P\le B\ell_0\log2`$, its final expectation is at most
$`3b\ell_0/4`$. It bounds the remaining entropy of $`X_S`$ in
expectation. Hence the part learns at least $`b\ell_0/4`$ entropy
in expectation and leaves expected log size at most
$`(1-b/4)\ell_0`$.

One sampling round has expected cost in nonfrequent queries at
most $`2xB\ell_0`$ in number and hence also in entropy. Thus in all
cases the mean entropy cost of a round is at most
$`O_c(\eta\ell_0+\sqrt{d\ell_0})`$. Since the cutoff is constant and
the mean deficit at each round, stopped if necessary, is at most
$`d_0`$, Jensen's inequality bounds the expected cost for this whole
part by $`O_c(\eta\ell_0+\sqrt{d_0\ell_0})`$. For uniform inputs
neither full-identification exception occurs, so the same bound
applies to the expected number of nonfrequent queries.

## Iteration

Repeat the construction on each terminal conditional family.
At the start of part $`j\ge1`$, the mean log size is at most
$`(1-b/4)^{j-1}L`$ and the mean deficit is at most $`D`$, using zero
for both quantities after termination. The initial frequent
queries preserve these bounds. By Cauchy--Schwarz the mean
cost in this part is at most
```math
O_c\!\left(\eta(1-b/4)^{j-1}L
             +(1-b/4)^{(j-1)/2}\sqrt{DL}\right).
```
Both series converge. Termination is almost sure since every
nonsingleton fibre has log size at least $`\log2`$.

Fix the auxiliary random choices to obtain a deterministic tree.
Indeed, termination occurs almost surely on each of finitely
many positive-probability rows. For fixed seeds the posterior
frequencies along a path are still computed by conditioning on
the answers, since all choices use only past observations and
the seeds. Choose a terminating realization with mean cost over
rows at most the asserted bound, measuring cost by number for
uniform counting. Remove any steps making no test and complete
zero-probability branches arbitrarily. This proves (1).


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

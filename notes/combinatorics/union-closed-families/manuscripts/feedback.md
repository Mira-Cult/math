# How much do queries at elevated frequencies predict?

[Back to the collection overview](../README.md)


Assume the [abundance infimum](nonattainment.md) is $`c<1/2`$.
Use natural logarithms. Let $`X`$ have any law on a finite
union-closed family $`F`$, and put
```math
L=\log|F|,\qquad D=L-H(X),\qquad p_i=\Pr(i\in X).
```
For numbers $`x_i\in[0,1]`$ take an initial sample $`A`$ by choosing
points independently with probabilities $`x_i`$, independently of $`X`$.
Reveal $`A,X_A`$. Now query additional bits adaptively, with choices
determined by the data so far. Stop when every unqueried point has
conditional inclusion probability at most $`c+\eta`$, where $`\eta\ge0`$.
For example, one may always query a point above this threshold if
one remains. Write $`O`$ for all the data, including the initial sample.
Finally take a fresh independent copy $`B`$ of the initial set of
points $`A`$, and reveal its bits. For prediction of point $`i`$
write
```math
O_i=(O,B,X_{B\setminus\{i\}}).
```
Thus the final sample cannot help by revealing the very bit being
predicted.

**Theorem.** For $`0<u\le v<1/2`$ there exist constants $`\delta,K>0`$
depending only on $`c,u,v`$ such that
```math
\boxed{\displaystyle
 \sum_{\substack{i:\ u\le p_i\le v\\ I(X_i;O_i)\le\delta}} x_i
       \le K\big(\eta L+\sqrt{DL}\big).}                     \tag{1}
```
In particular, under uniform counting and a common initial sampling
probability $`x>0`$, all but at most $`K\eta L/x`$ points with frequencies
in $`[u,v]`$ have at least $`\delta`$ mutual information with the
corresponding observations. For example, along regular families approaching $`c`$
one may take $`x`$ arbitrarily small and $`\eta`$ a sufficiently small
constant times $`x`$ to predict a fixed positive fraction of all
the points. The prediction statement concerns the full data,
which can include the bit itself in the initial sample or
in the intermediate queries.

## Proof

Use the notation and [finite inequality (3)](common-patterns.md#a-finite-bound)
of the common pattern estimate, including its alternative linear error.
There one may allow the transcript $`T`$ to query points of $`S`$
as well as external points. In fact the fibres with specified
$`X_S,T`$ still form a partition at fixed $`R`$, and the answers on
$`S`$ are fixed across the draws just like the other answers in $`T`$.
Thus the pre-erasure unions still follow the query path, and the
same entropy calculations hold. One may also use an auxiliary
independent random seed for the query rule, including it in $`T`$.
At fixed $`R`$ condition on the seed in the fibre calculations.
The seed is independent of the original row, so the input cost is
$`H(T\mid X_S,R)`$ minus the entropy of the seed. In the output
calculation use the uniform row together with the same random seed
as reference. The output gain is at least $`H(T\mid Y_t,R)`$ minus
that same entropy, since the conditional probability of the full
transcript includes the probability of the seed. They cancel.
These observations also hold if the seed distribution depends
only on $`R`$.

Consequently, for a fixed $`S`$ with all $`p_i\in[u,v]`$ and $`W=(R,X_R)`$
as in that estimate, whenever the stopping condition holds we have
```math
g|S|\le K_0\big[
   C(S)+I(T;X_{S\setminus R}\mid W)+\eta L+\sqrt{DL}\big],   \tag{2}
```
where $`C(S)=\sum_{i\in S}h(p_i)-H(X_S)`$ is total correlation,
and $`g,K_0>0`$ depend only on $`c,u,v`$. Indeed the term $`B`$ is
zero at stopping. Take $`\xi=\sqrt{D/L}`$ in (3), with a limit if
$`D=0`$. We may suppose $`L>0`$ since otherwise (1) is immediate.

Now fix any subset $`U`$ of points with $`p_i\in[u,v]`$. Thin $`A\cap U`$
by retaining each of its points independently with the probability
$`r=1/[2(1-v)]`$ in the common pattern estimate. Call the result $`R`$.
Extend $`R`$ to a random $`S\subseteq U`$ as follows. Include each
$`i\in U\setminus R`$ independently with probability
```math
\frac{(1-r)x_i}{1-r x_i},
```
using randomness independent of $`X,A,O`$ given $`R`$. Thus $`S`$
is an independent sample on $`U`$ with probabilities $`x_i`$, and
given $`S`$ the set $`R`$ is an independent $`r`$-sample of $`S`$.

For each fixed $`S`$ use (2) with transcript $`T=O`$. Indeed given
$`R`$, the initial sample $`A`$ is an independent seed with its
conditional law given $`R`$, unaffected by conditioning on $`S`$.
Read the remaining initial bits and execute the original rule.
Knowing $`S,R`$ does not affect the posterior given $`O`$ since they
were sampled from $`A`$ with independent randomness. Thus the
stopping condition holds. Define
```math
P=\sum_{i\in U}x_i I(X_i;O_i).
```
We show that the mean of $`C(S)`$ over $`S`$ is at most $`P`$ and the
mean of the transcript information term in (2) is at most $`P`$.

First expand $`C(S)`$ by a fixed order as the sum of the mutual
informations of each point in $`S`$ with its predecessors in $`S`$.
Given inclusion of $`i`$, its predecessors have the same sampling
law as those in $`A\cap U`$. These and their values are observed
in $`O`$, so the expected sum is at most $`P`$ by data processing.

For the second bound put $`D'=S\setminus R`$. At fixed $`R`$ this
is an independent sample of $`U\setminus R`$ with probabilities
$`y_i=(1-r)x_i/(1-r x_i)\le x_i`$. It is conditionally independent
of $`X,O`$ given $`R`$. For a fixed realization $`R_0,D_0`$ of these
sets, the relevant mutual information is bounded above by
```math
\sum_{i\in D_0}\left[
 h(p_i)-H(X_i\mid O,X_{D_0\cap\{j:j\lt i\}},R=R_0)\right].
```
Indeed use subadditivity for the entropy before observing $`O`$,
and the chain rule afterwards, noting that $`X_{R_0}`$ is known
from $`O`$ at fixed $`R_0`$. Given $`R_0`$ and $`i\in D'`$, couple the
predecessors in $`D'`$ to be a subset of $`B\setminus\{i\}`$, using
only auxiliary randomness independent of the row and queries.
Averaging the summand over the predecessors is therefore bounded
above by
```math
h(p_i)-H(X_i\mid O_i,R=R_0).
```
This is nonnegative since the row is independent of $`R`$.
The chance of inclusion in $`D'`$ is at most $`x_i`$. Average over
$`R`$ and use that $`R`$ gives no extra information about $`X`$ given
$`O_i`$, since $`A`$ is known. This gives the claimed bound $`P`$.

Averaging (2) now yields
```math
g\sum_{i\in U}x_i\le K_0\big[2P+\eta L+\sqrt{DL}\big].
```
Take $`\delta=g/(4K_0)`$ and use as $`U`$ exactly the points in
the sum in (1). This proves (1).


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

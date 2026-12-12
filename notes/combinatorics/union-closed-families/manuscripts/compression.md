# Compression to linearly many labels near the abundance infimum

[Back to the collection overview](../README.md)


Consider the [sharp endpoint Frankl's union-closed sets conjecture](../README.md#the-conjecture).
Suppose the [abundance infimum](nonattainment.md) $`c`$ is strictly below
$`1/2`$. Use natural logarithms. Let $`X`$ have law $`\nu`$ on a finite
union-closed family $`\mathcal F`$ and put $`L=\log|\mathcal F|`$.
Consider any sequence with
```math
L\to\infty,\qquad H(\nu)=L-o(L),\qquad
 \max_i\Pr_\nu(i\in X)\le c+o(1).
```

**Theorem.** For each $`\epsilon>0`$ there is a constant $`K(c,\epsilon)`$
such that, for all sufficiently late terms, some projection onto
at most $`K(c,\epsilon)L`$ labels admits a law of entropy at least
$`(1-\epsilon)L`$ with all marginals at most $`c+\epsilon`$.

The output law may differ from the projection of $`\nu`$. This removes
the extra hypotheses in the
[record compression argument](record-entropy.md#compression-under-a-bound-on-prediction-errors).
The proof keeps the original family throughout a sequence of
refinements. At each step we compare the sizes of possible unions
to their sizes **before that step**. This lets the comparisons
telescope and requires only one correction of frequencies at the end.

Use the [universal distribution](random-families.md) $`\beta`$ on
integers $`t\ge2`$. With the notation of
[the record estimate](record-entropy.md#comparing-the-entropies-of-records),
put
```math
p=c+(1-2c)/16,\quad q=1-p,\quad \gamma=(1-2c)/4.
```
We need the two bounds
```math
\sum_t t\beta_t\le1/c,\qquad
 \sum_{t=2}^6\beta_t t q^{t-1}\ge1+\gamma.                     \tag{1}
```
The constants in $`O(\cdot)`$ below can depend on $`c`$.

## A short record for a projection

After dropping identical incidence columns we have at most
$`2^{|\mathcal F|}`$ labels, with no entropy loss. Suppose $`U`$ consists
of at most $`e^x L`$ of these labels, where $`x\ge1`$. There is a map
$`P`$ on rows of $`\mathcal F`$ such that
```math
P(y)\subseteq U\setminus y,\qquad
 P(y)\setminus z\subseteq P(y\cup z),\qquad
 |P(y)|\le C L,\quad C=C_0 x,                                 \tag{2}
```
for an absolute constant $`C_0`$. Moreover $`y\cap U`$ is the largest
projected row avoiding $`P(y)`$.

For a fixed order on $`U`$, mark an omitted label $`i`$ in $`P(y)`$ if
some row containing $`i`$ agrees with $`y`$ on the earlier labels in
$`U`$. Union of the witnessing row with $`z`$ proves the second
inclusion. If a projected row has a label outside $`y`$, take its
union with $`y\cap U`$. The earliest added label belongs to the
original projected row and is marked. This proves the assertion
about the largest row.

Choose the order uniformly at random. Use a first block of
$`h=\lceil 6L/\log2\rceil`$ labels or all remaining labels if fewer.
After any prefix of length $`b`$ consisting of completed blocks use
the next $`b`$ labels as a block, truncating at the end. If a block
following such a prefix has at least $`h`$ marks at a row $`y`$, there
is a row $`w`$ with $`w\setminus y`$ avoiding the prefix and hitting
the block at least $`h`$ times. Indeed take the union of the witnesses.
For a fixed pair $`w,y`$ this has probability at most $`2^{-h}`$. Given
the number $`j\ge h`$ of hits among the prefix and block together,
the chance all are in the block is at most $`2^{-j}`$. There are
at most $`|\mathcal F|^2`$ pairs and at most $`1+|\mathcal F|`$ blocks
after the first. Hence a union bound gives an order with at most
$`h`$ marks in every block at every row. Since there are $`O(1+x)`$
blocks this proves (2).

## Tracking possible unions

At each step we have a finite random symbol $`A`$. Each of its values
$`a`$ specifies a nonempty union-closed subfamily $`F_a\subseteq\mathcal F`$
and a law $`\rho_a`$ supported there. We refer to this list together
with its probabilities as a state. Write $`Y`$ for the row obtained
by sampling $`A`$ and using its law. Define
```math
H_*=H(Y\mid A),\qquad
 K_t=\mathbb E\log|F_{A_1}\vee\cdots\vee F_{A_t}|,\qquad
 d=K_1-H_*,\qquad \Psi=\sum_{t\ge2}\beta_t K_t-H_* ,
```
where the symbols are independent and $`\vee`$ takes all unions of
one row from each family. Initially there is just one symbol with
family $`\mathcal F`$ and law $`\nu`$, so $`d=\Psi=L-H(\nu)`$.
All $`K_t`$ are between zero and $`L`$.

A refinement uses a fixed record $`R(y)\subseteq P(y)`$ of the form
$`P(y)\cap S`$ for a subset $`S\subseteq U`$. Require that every site
in $`S`$ has probability at most $`p`$ in the law of $`Y`$. Put
```math
M=\mathbb E|R(Y)|,\qquad h_R=H(R(Y)\mid A).
```
Choose an integer $`k\ge6`$. Draw $`k`$ independent samples $`(A_j,Y_j)`$
of $`(A,Y)`$. Observe their symbols, their records $`r_j=R(Y_j)`$,
and all their bits on $`T=\bigcup_{j=1}^k r_j`$. Call these data $`W`$.
Given $`W`$ the rows are independent since after fixing the individual
symbols and records the extra bit tests act separately.

The new state is random, determined by $`W`$. It has $`k`$ equally likely
symbols, indexed by the draws. At index $`j`$ use the conditional law
of $`Y_j`$ given $`W`$ and the family
```math
F'_j=\{y\in F_{A_j}:r_j\subseteq R(y),\ y\cap T=Y_j\cap T\}.
```
It contains the conditional support and is union-closed by (2).
Averaged over $`W`$, the new mixture of row laws is the old mixture.

Writing primes for quantities in the new state, for any $`\lambda>0`$
we have
```math
\begin{aligned}
 H_*-\mathbb E H'_* &\le h_R+kM\log2,\\
 \mathbb E d' &\le d+\lambda M+CL e^{-\lambda},\\
 \mathbb E\Psi' &\le\Psi-\gamma h_R+
 O\big((k+\lambda+1)M+CL e^{-\lambda}+L/\sqrt k\big).
 \end{aligned}                                               \tag{3}
```
The expectations are for this one refinement of a fixed state.
For the first inequality, fix $`j`$ and condition on the other
symbols and records. Besides its symbol, the new information about
$`Y_j`$ consists of its own record and the extra bits on $`T`$, averaging
at most $`h_R+\mathbb E|T|\log2`$ in entropy.

For the second inequality keep the same conditioning and fix
$`A_j=a`$. For each possible record $`r`$ and its extra bits $`b`$ let
$`F'_{r,b}`$ be the corresponding family. For fixed $`r`$, $`T`$ is fixed
and the extra bits give disjoint families. Hence
```math
\sum_{r,b}e^{-\lambda|r|}|F'_{r,b}|
 \le\sum_{y\in F_a}(1+e^{-\lambda})^{|R(y)|}
 \le|F_a|\exp(CL e^{-\lambda}).
```
Apply the log-sum inequality with the cell probabilities
$`u_{r,b}`$. The new mean deficit under this conditioning is
$`\sum u_{r,b}\log(|F'_{r,b}|/u_{r,b})-H(\rho_a)`$, by the
entropy chain rule. This gives the second inequality after averaging.

For the third inequality consider $`t`$ independent draws from the
new symbols. On distinct indices, relabel the selected samples as
$`1,\ldots,t`$. Their old symbols and rows before observation have
the original independent laws. For $`2\le t\le6`$ set
```math
B_j=r_j\setminus\bigcup_{1\le l\le t,\ l\ne j}Y_l,
 \qquad Q=\bigcup_{j=1}^t B_j,qquad
 \mathbf A=(A_1,\ldots,A_t).
```
The extra bits specify $`Q`$. Every possible union $`y`$ from these
new families belongs to
$`B=F_{A_1}\vee\cdots\vee F_{A_t}`$ and satisfies $`Q\subseteq R(y)`$
by (2). Conditional on the old symbols, the counts of these
restricted sets, summed over $`Q`$ with weights $`e^{-\lambda |Q|}`$,
are at most $`|B|\exp(CL e^{-\lambda})`$ as before. The expected
log size therefore falls from $`K_t`$ by at least
```math
H(Q\mid\mathbf A)-t\lambda M-CL e^{-\lambda}.               \tag{4}
```

To estimate the entropy, $`B_j`$ retains the marks of draw $`j`$ on
a mask coming from the other rows. Condition on the other rows
as well as the symbols and use the chain rule in a fixed order.
Each retained bit contributes at least its entropy under its own
symbol given all earlier bits of that record. The mask is independent
of draw $`j`$, and on averaging it retains each site with probability
at least $`q^{t-1}`$. Thus $`H(B_j\mid\mathbf A)\ge q^{t-1}h_R`$.
Conditional on $`\mathbf A`$ the $`r_j`$ are independent. Since $`B_j`$
is a subset both of $`r_j`$ and of $`Q`$,
```math
H(Q\mid\mathbf A)\ge\sum_j I(r_j;Q\mid\mathbf A)
 \ge t q^{t-1}h_R-t(t+1)M\log2 .
```
For $`t>6`$ on distinct indices we use just containment in $`B`$.
On a collision we use the bound $`L`$. The collision probability
is at most $`\min(1,\binom t2/k)\le t/\sqrt k`$. For $`t\le6`$ replacing
the distinct-index bound by $`L`$ costs $`O(L)`$ on a collision, since
$`h_R\le L`$. Summing against $`\beta`$ and using (1) and the first
inequality of (3) proves the last inequality of (3).

## Reducing the number of labels

We describe one stage. At its start there are at most $`e^x L`$
current labels in $`U`$, for a large parameter $`x`$. Fix $`P`$ as in (2)
for this projection for the entire stage. Use parameters
```math
k=\lceil x^{1/16}\rceil,\quad \lambda=3\log x,\quad
 \delta=x^{-1/64},\quad b=x^{1/8},\quad \eta=e^{-\sqrt x}.
```
We use five refinements. The cap on all current labels at the
start of each refinement increases by $`\delta`$ after it. We will
ensure all these caps stay below $`p`$.

After each refinement, flag and remove every current label whose
new marginal exceeds the old cap plus $`\delta`$. For a fixed label
$`i`$ of old marginal $`v_i`$, the new marginal is the conditional
mean given $`W`$ of $`k^{-1}\sum_j 1_{i\in Y_j}`$. Even conditional
on a single entire sample $`(A_j,Y_j)`$, the probability of flagging
is at most $`e^{-k\delta^2/2}`$ for large $`x`$. Indeed the conditional
mean of the sum of the other centered bits given $`W,A_j,Y_j`$
is the same as given $`W`$ by conditional independence. Flagging
forces that mean above $`k\delta-1\ge k\delta/2`$. Jensen's
inequality for the exponential conditional on the single sample,
then the independent bounded summand estimate, gives the bound
as in [the frequency correction](record-entropy.md#controlling-frequencies).

If $`D`$ is the set flagged at this refinement, it follows that
```math
\mathbb E\,\mathbb E_{\rm new}|P(Y)\cap D|
 \le CL e^{-k\delta^2/2}.                                   \tag{5}
```
Here the inner expectation uses a row of the new mixture. Indeed
average the intersections for the actual $`k`$ sampled rows, using
the conditional bound just proved. Future refinements preserve
this estimate in expectation because the mixture row law is
preserved on average. We keep the families on the original
ground even after flagging.

For the first four refinements track a subset $`I`$ of the current
labels, initially all of $`U`$. At each of these steps write
$`R_i=1_{i\in P(Y)}`$ for $`i\in I`$ and $`p_i^*=\Pr(R_i=1)`$ in the
old state. Form $`S\subseteq I`$ greedily, starting empty and adding
any $`i`$ with
```math
H(R_i\mid A,R_S)>b p_i^*.
```
Use the final $`R_S`$ as the record for this refinement, identifying
its bits with $`P(Y)\cap S`$. By the chain rule and termination,
```math
M\le L/b,\qquad
 \sum_{i\in I} H(R_i\mid A,R_S)\le b\,\mathbb E|P(Y)\cap I|.
                                                               \tag{6}
```
Indeed the entropy of all the selected bits given $`A`$ is at most $`L`$.

Reserve for the next stage all labels in $`I`$ having probability
of a mark above $`\eta`$ in at least one of the $`k`$ new conditional
laws, except for flagged labels. Remove the reserved and flagged
labels from $`I`$, and remove flagged labels also from any earlier
reservations. There are at most $`k C L/\eta`$ new reservations in
one step by (2). For the new set $`I'`$,
```math
\mathbb E\,\mathbb E_{\rm new}|P(Y)\cap I'|
 \le\frac b{\log(1/\eta)}\mathbb E_{\rm old}|P(Y)\cap I| .   \tag{7}
```
Indeed in each new component a remaining mark of probability
$`u\le\eta`$ has $`u\le h(u)/\log(1/\eta)`$, with $`h`$ binary
entropy. Drop the restriction to remaining sites when summing
the entropies, then average over the data. Conditioning on the
extra observations only decreases the mean conditional entropies,
so (6) gives (7).

After four steps the expected size of the remaining record is
at most
```math
CL\left(\frac b{\log(1/\eta)}\right)^4=O(x^{-1/2}L).
```
Use that whole remaining record $`P(Y)\cap I`$ in the fifth
refinement. Flag as before. Take as next ground $`U'`$ the surviving
reservations. Deterministically,
```math
|U'|\le4k C L/\eta\le\exp(x^{2/3})L                         \tag{8}
```
for all sufficiently large $`x`$. Within each posterior component
the fifth record is known exactly. Subsequent refinements condition
further within components, so that record stays fixed there.
The same holds for the records of all earlier stages. Given the history,
a final symbol identifies its ancestor at each preceding refinement,
even if families coincide, since symbols are draw indices.

The projection onto $`U`$ can therefore be recovered within a final
component from the projection onto $`U'`$ and the records $`P(Y)\cap D`$
for the sets flagged in this stage. Indeed we know all marks at
omitted-from-the-projection sites, and all absences in $`U'`$.
The known omissions include $`P(Y)`$ and are omitted by $`Y`$. Use
the largest-row property of (2). The expected entropy cost of
specifying each flagged record, even at the end of all stages, is
at most
```math
2x\,CL e^{-k\delta^2/2}+L e^{-x}=O(x^{-1/64}L).              \tag{9}
```
For a random subset $`V`$ of $`U`$ the entropy inequality
$`H(V)\le 2x\mathbb E|V|+|U|e^{-2x}`$ follows by comparing with
weights $`e^{-2x|V|}`$. Apply this within final components and use (5).

## Summing the estimates

Start with all distinct labels and $`x=\log(n/L)`$, where $`n`$
is their number. Fix a large constant $`B_0`$. Stop as soon as
$`x\le B_0`$, using $`x^{2/3}`$ as the next parameter after a stage.
Throughout the process
```math
\sum_{\rm stages} x^{-1/64}=O(B_0^{-1/64})=:O(\omega),
```
since the parameters grow by the power $`3/2`$ when read backwards.
Thus the final marginal cap is $`c+o(1)+O(\omega)`$ and all caps
are below $`p`$ for $`B_0`$ large and sufficiently late terms.

In (3), (6) and the expected size bound for step five give
total expected error $`O(x^{-1/64}L)`$ per stage for each inequality.
In detail the error terms are bounded after division by $`L`$ by a
constant times
$`(k+\lambda+1)(x^{-1/8}+x^{-1/2})+x e^{-\lambda}+1/\sqrt k`$,
which suffices. Write $`T_H`$ for the sum of the expectations of
$`h_R`$ over all refinements. In the final random state let $`J`$ be
the final label set and put
```math
g=H(Y\mid A,Y\cap J).
```
By applying the reconstruction in reverse order with (9), and
summing (3) from the initial state, we obtain
```math
\begin{aligned}
 \mathbb E g+\mathbb E d &\le o(L)+O(\omega L),\\
 \mathbb E H_* &\ge L-T_H-o(L)-O(\omega L),\\
 \mathbb E\Psi &\le -\gamma T_H+o(L)+O(\omega L).
 \end{aligned}                                              \tag{10}
```
The terms involving $`d`$ or $`\Psi`$ on the left are the final values.
These estimates do not multiply the initial deficit by a factor
depending on the number of stages.

## One application of the universal inequality

Condition on the whole history selecting the final state. Project
each family $`F_a`$ and law $`\rho_a`$ onto $`J`$. The mean entropy after
projection is $`H_*-g`$, and the mean gap to the corresponding log
family size is at most $`d+g`$. Apply
[the negative-cylinder estimate (15)](equal-readings.md#large-upper-sets-for-laws-of-nearly-full-entropy)
within each projected component at tolerance $`\sqrt\omega`$. This
gives a random union-closed subfamily of that projection with mean
frequencies bounded above by the projected law's marginals plus
$`\sqrt\omega`$, and mean log size, on averaging over the components,
at least
```math
H_*-g-(d+g)/\sqrt\omega.
```
If $`J`$ is empty just use the singleton empty row. We may always
regard projections as families on the old ground with erased
labels absent.

Mix in the singleton empty row with probability $`O(\sqrt\omega)+o(1)`$
sufficient to bring all mean frequencies down to at most $`c`$.
This costs at most that probability times $`L`$ in mean log size.
For $`t`$ independent draws, in the absence of the added symbols the
log union count is bounded by that of the original $`t`$ component
families. If any added symbol appears we use $`L`$, since all unions
still lie in the projection of $`\mathcal F`$ unless all symbols
are the added one, when the count is one. Averaging this cost
against $`\beta`$ uses only its first moment. Thus the
[universal random family inequality](random-families.md) gives
```math
\Psi\ge -g-(d+g)/\sqrt\omega-O(\sqrt\omega L)-o(L).
```
Average and use (10) at fixed $`B_0`$. Since $`\gamma>0`$, this gives
$`T_H\le O(\sqrt\omega L)+o(L)`$ and consequently
```math
\mathbb E[H_*-g]\ge L-O(\sqrt\omega L)-o(L).
```
Choose $`B_0`$ sufficiently large depending on $`c,\epsilon`$.
Some realization has projected component entropy on average at
least $`(1-\epsilon)L`$. Mixing those projected laws can only increase
entropy. Its marginals are within the asserted cap, and
$`|J|\le e^{B_0}L`$ by (8), proving the theorem.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

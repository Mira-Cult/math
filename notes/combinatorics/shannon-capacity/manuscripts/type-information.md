# Information and state distributions at the seven-cycle threshold

We strengthen the [fixed automaton obstruction](type-endpoint.md)
by allowing arbitrary code families and arbitrary distributions
on their words. Any family attaining the Lovász exponent at a
seven-cycle contact type must have information density tending
to infinity in probability across a typical cut of its words,
for every ordering of the coordinates. Even if the family has a different nondeterministic
automaton at every length, no bounded number of states can carry
a positive fraction of the probability at typical cuts.

The argument uses two features of the
[weighted endpoint](type-endpoint.md#contact-types). The
exposed face of the theta body controls the local frequency of
the letters $`0,2`$. A four-cycle on the tight-edge labels
excludes these letters from certain stationary processes.

## Statements

Replace $`1`$ in $`C_7`$ by two separated
twins $`1_U,1_V`$. Write $`L`$ for the label of a letter in
the clique partition
```math
        U=\{0,1_U\},\quad V=\{2,1_V\},\quad
        W=\{3,4\},\quad Z=\{5,6\}.
```
Call $`0,2`$ endpoints. Fix any strictly positive probability
vector $`\lambda`$ on the four labels and put
```math
                    \beta=(\lambda_U+\lambda_V)/9.
```
Let $`X=(X_1,\ldots,X_n)`$ have **any** distribution supported
on an independent set in the strong power of the split graph.
Use $`L`$ coordinatewise and natural logarithms. Assume
```math
 D(\mathcal L(L(X))\Vert\lambda^{\otimes n})=o(n),\qquad
         \frac1n\mathbb E\,\#\{i:X_i\in\{0,2\}\}\to\beta.        \tag{1}
```

**Theorem on information density.** For cut $`i`$ with $`1\le i\le n`$, put
```math
       j_i(X)=\log\frac{P(X)}{P(X_{\le i})P(X_{>i})},
```
using $`P`$ for the law of $`X`$ and its marginals.
For every finite $`M`$,
```math
                       \frac1n\sum_i\Pr(j_i(X)\le M)\to0.        \tag{A}
```
Thus the average total variation distance from the product
of the two marginals tends to one. Indeed on $`j_i>M`$ the
product probability is at most $`e^{-M}`$. In particular (A)
implies the mutual information statement, since
$`\Pr(j_i<-t)\le e^{-t}`$ and hence
$`\mathbb E j_i\ge M\Pr(j_i>M)-1`$ for $`M>0`$.
Splitting $`1`$ independently into twins leaves $`j_i`$
unchanged, since the splitting probabilities cancel.

Thus for any fixed $`M`$,
```math
       \frac1n\#\{i:I(X_1,\ldots,X_i\,;\,
                         X_{i+1},\ldots,X_n)\le M\}\to0 .         \tag{2}
```
This holds with the coordinates in any order, even one chosen
separately at each length.

These conditions are necessary for attaining the entropy bound
at any of the types $`p_i=d_i x_i^*`$ of the [endpoint argument](type-endpoint.md#contact-types),
where $`d_i`$ is the sum of incident probabilities of the edges
$`01,12,34,56`$ in the unsplit cycle. Indeed take a uniform
codeword of a single type approaching $`p`$, with rate approaching
$`-\sum_i p_i\log d_i`$. At each occurrence of $`1`$, choose the
twin independently with probabilities
$`\lambda_U/d_1,\lambda_V/d_1`$. Labels identify the lifted word
by independence. Thus the divergence in (1) is minus the log code
size minus the expected sum of the original $`\log d_i`$.
The endpoint frequency tends to $`\beta`$, and each mutual
information is unchanged by the independent splitting, since
the original letters can be recovered locally. Thus both
(A) and (2) apply to the unsplit code itself.

Let $`C_n`$ be the split codes in (1). Realize them as the accepted words of arbitrary layered
automata with a common start and finish. The automata may vary
with $`n`$, may be nondeterministic and have no bound on their
numbers of states. Each edge emits one letter and advances by
one layer. For any assignment of an accepting path to each word,
let $`S_i`$ be its state after $`i`$ letters.

**Theorem on states.** Under (1) one necessarily has
```math
                 \frac1n\sum_{i=1}^{n}\max_s
                        \Pr(S_i=s)\ \longrightarrow\ 0.        \tag{S}
```
Thus even a positive fraction of cuts through the code with a
single state carrying positive mass is impossible. For any fixed
positive required mass in (S), there is a uniform positive gap
in the sum of the normalized divergence and the absolute error
in the second condition of (1) for sufficiently large $`n`$.
Otherwise a sequence would contradict (S).

One may assume the layered automaton is finite at each length,
since the selected accepting paths form a finite subautomaton.
The conclusion also holds for unsplit contact codes. To see this,
replace each transition emitting $`1`$ by two transitions with the
same states emitting the two twins, and lift the path choices
accordingly.

The two conclusions hold under arbitrary permutations of word
positions, since the hypotheses do. In the automaton conclusion
the order is the order in which the symbols are read. For example
the first conclusion alone excludes bounded deterministic memory
on near-optimal uniform codes whenever conditioning on the state
separates the past and future. The second handles nondeterministic
acceptance and arbitrary choices of paths directly.

We use the entropy chain rule, conditioning and subadditivity.
Write $`D`$ for relative entropy, $`I`$ for mutual information,
and $`H`$ for entropy, all in nats. We first prove (A) by
a stationary limit and then obtain (S) by changing the code
law to reward visits to selected states.

## Information across cuts

### A stationary marked law

Suppose (A) fails. Pass to a subsequence on which its left
side is bounded below and mark a cut on a **sampled path**
if $`j_i(X)\le M`$. Write $`M_i`$ for this random mark
indicator. Extend the letters and indicators by fixed symbols
and zeros outside the word. Translate the joint **law** of
letters and marks to a uniformly chosen origin. Take a weak
subsequential limit in the space of probability measures on
the two-sided finite-alphabet shift, which is compact in the
topology of finite marginals. Thus we have a random law $`\mu`$
whose distribution is stationary, since a shift only changes
the two boundary terms of the averaging. Sample the letters
and marks according to $`\mu`$. Write $`\ell=L(X)`$.
A path is active if it has at least one mark. This has positive
probability. All conditional laws are on standard Borel spaces.
They can be obtained on cylinders by conditioning on increasing
finite windows and taking martingale limits.

We need two properties of this limit.

1. Almost surely under the choice of $`\mu`$, the labels under
   $`\mu`$ have law $`\lambda^{\otimes\mathbb Z}`$. Indeed for any
   fixed $`k`$ the sum of the divergences of all $`k`$-windows
   from the product label law is at most $`k`$ times the divergence
   in (1), apart from boundary windows. Use superadditivity against
   a product law on disjoint blocks in each of the $`k`$ phases.
   Thus the labels are iid independently of the random law.

2. For every finite interval $`J`$ and every function $`F`$ of
   its letters whose fibers consist of pairwise confusable words,
   almost surely
   ```math
                     H_\mu(F(X_J))\ge |J| H(\lambda).           \tag{3}
   ```
   Indeed at finite length the labels determine the codeword.
   On disjoint $`k`$-blocks in one phase use $`F`$ wherever it
   has smaller entropy than the block labels, and use the labels
   everywhere else, including at the ends. The combined outputs
   still identify the word. Thus by entropy subadditivity the
   sum of all positive savings in that phase is at most
   $`\sum_i H(L(X_i))-H(L(X))`$, bounded by the divergence in
   (1). Average over positions, use continuity and property 1.
   There are only finitely many partitions for each fixed size.

We will use a conditional form of the second property.
For almost every $`\mu`$, any event $`A`$ of positive
$`\mu`$-probability $`p`$, any finite interval $`B`$ and any
function $`F`$ on its letters with confusable fibers, the law
$`\nu=\mu(\cdot\mid A)`$ satisfies
```math
                H_\nu(F(X_B))\ \ge\
                            H_\nu(L(X_B))-\frac{\log 2}{p}.       \tag{B}
```
Indeed output one flag indicating $`A`$, followed by $`F(X_B)`$
on $`A`$ and $`L(X_B)`$ otherwise. Even if the flag is random
given the block, this is a mixture of deterministic maps with
confusable fibers. By entropy concavity the output entropy is
at least $`H_\mu(L(X_B))`$, using (3) for each
deterministic map. On the other hand the flag costs at most
$`\log 2`$. Subtract the contribution on $`A^c`$ and use
$`H_\mu(L(X_B))\ge H_\mu(L(X_B)\mid\mathbf1_A)`$.
This proves (B), including $`p=1`$.

### Concentration on long intervals

Let
```math
  B(z)=\max_{x\in\mathcal K(C_7)}
  \{d\cdot x+(e^z-1)(d_0 x_0+d_2 x_2)\}\quad (z\ge0).
```
Then $`B(0)=1`$ and $`(\log B)'_+(0)=\beta`$.
Indeed the maximizers at zero have all four edges tight,
and there $`x_0=x_2\le1/9`$ with equality possible, by
the [angle argument](type-endpoint.md#equivalent-first-derivative). The directional derivative follows by compactness.

Write $`\mu_n`$ for the law in (1).
For any set $`J`$ of positions, let $`N_J`$ count the endpoints
there. We claim
```math
       \sum_{u\in C_n}\lambda^{\otimes n}(L(u))\exp(zN_J(u))
                        \le B(z)^{|J|}.                          \tag{C}
```
Fix the labels off $`J`$. The retained subwords are distinct
and independent. Choose one of the two twins independently
at each retained position with probabilities
$`\lambda_U/d_1,\lambda_V/d_1`$, keeping only subwords using
that twin whenever they have a $`1`$ there. On projecting back
to the seven-cycle these subwords remain independent. Weight
them using $`d`$, with endpoint weights multiplied by $`e^z`$.
Their total is at most $`B(z)^{|J|}`$ by the weighted entropy
bound applied as in the [weighted endpoint proof](type-endpoint.md#equivalent-first-derivative), since a finite power
cannot exceed the capacity raised to its length. Taking the
expectation restores the split weights. Average over the fixed
labels to obtain (C).

Partition into disjoint $`k`$-blocks in any fixed phase.
The sum of $`(N_J-k\beta)_+`$ over these individual blocks
equals the maximum of $`N_J-\beta|J|`$ over unions of blocks.
Exponentiate with parameter $`z>0`$, bound this maximum by
summing over at most $`2^{n/k}`$ unions and apply (C).
Changing to $`\mu_n`$ by Jensen's inequality costs the
divergence in (1) on the logarithmic scale, since the labels
identify the codeword. Divide by $`nz`$, average over phases
and take the stationary limit. We obtain
```math
    \mathbb E\left(\frac{N_{[1,k]}}k-\beta\right)_+
         \le \frac{\log 2}{kz}+
                   \frac{\log B(z)-z\beta}{z}.
```
Here $`\log B(z)\ge z\beta`$ by testing $`x^*`$.
Letting $`k\to\infty`$ and then $`z\downarrow0`$ makes
the positive part tend to zero. The mean endpoint frequency
is $`\beta`$ by (1), so the negative part tends to zero as
well.
This gives for the stationary limit
```math
       \mathbb E\left|\frac1k\#\{i\in[1,k]:X_i\in\{0,2\}\}
                            -\beta\right|\ \longrightarrow 0.   \tag{4}
```
In particular endpoints cannot vanish identically on the active
event, since that has positive probability.

### Positive atoms on marked paths

We use the following finite-length estimate for any interval
$`B=(i,j]`$ and $`u>0`$:
```math
 \Pr\big(M_i=M_j=1,\ -\log P(X_B\mid L(X_B))>2M+u\big)
                                               \le3e^{-u/3}.     \tag{5}
```
To prove it denote the three consecutive parts by $`R,B,S`$,
using these letters also for the random subwords.
For random variables $`Y,Z`$ let
$`j(Y;Z)=\log[P(Y,Z)/(P(Y)P(Z))]`$, and define the conditional
version by replacing each law by its conditional law. Since
$`B`$ is determined by its labels and the outside,
```math
 \begin{aligned}
    j_i+j_j
        &= j(B;R,S)+j(R;S)+j(R;S\mid B)\\
        &= -\log P(B\mid L(B))+j(L(B);R,S)
                                       +j(R;S)+j(R;S\mid B).
 \end{aligned}
```
Each of the three information densities on the last line has
lower tail at $`-v`$ at most $`e^{-v}`$, by summing the
corresponding product probabilities. This proves (5).

The same inequality holds in the stationary limit, using
$`\mu`$ for the conditional probabilities inside the event
and averaging over the random law. Indeed the event can be
written with a strict inequality between finite cylinder
probabilities and fixed marks, so the open-set inequality
for weak convergence applies. If the conditional probability
inside uses all **right half-line** labels $`L(X_{>i})`$
instead, then (5) holds with right side $`4e^{-u/4}`$.
This follows from one more lower-tail bound on the log ratio
of the new conditional probability to the old one. The
left half-line version holds too.

Almost surely on $`M_i=1`$, the observed right half-line word
has positive conditional point mass given its own labels.
Otherwise let $`E_i`$ be the event of $`M_i=1`$ and zero
conditional point mass. On $`E_i`$, the conditional probabilities
of $`X_{(i,j]}`$ given the half-line labels decrease to zero
as $`j\to\infty`$. Hence the improved (5) gives
```math
     \limsup_{j\to\infty}\Pr(E_i\cap E_j)
       \le\limsup_{j\to\infty}\Pr(E_i\cap\{M_j=1\})
       \le 4e^{-u/4}.
```
Let $`u\to\infty`$. Such vanishing correlations force
$`\Pr(E_i)=0`$, by the second moment of the average of
$`\mathbf1_{E_i}`$ over a long interval and stationarity.
The left case follows by reflection.

Being a conditional atom is preserved almost surely under
adding or removing finitely many initial letters and their
labels. Indeed one can partition an atom into finitely many
extensions or condition on a finite mixture, retaining positive
mass on the observed case. Thus on active paths every half-line
is an atom given its own labels. The full word is also an atom
given the full labels. For instance, index each half-line atom
in the corresponding countable list given its labels. Conditional
on all labels and activity the two indices still range in
a countable set, and together determine the word.

### Separation on the retained atoms

For each $`m`$ define the event $`A`$ that the sampled path
is active and its full word is an atom of mass at least $`1/m`$
in the law of letters given all labels under $`\mu`$.
This event is stationary in the joint process of random laws,
words and marks. Write $`p=\mu(A)`$, taking quantities weighted
by $`p`$ below to be zero when $`p=0`$. Under
$`\nu=\mu(\cdot\mid A)`$, there are at most $`m`$ possible
words conditional on all labels.

In particular
```math
     \lim_{k\to\infty}\frac1k
       \mathbb E\big[p H_\nu(X_{[1,k]}\mid L(X_{[1,k]}))\big]=0. \tag{D}
```
To see this, fix $`b,r`$. Partition $`[1,k]`$ into $`b`$-blocks,
omitting boundary pieces so each retained block has at least
$`r`$ letters on either side. Bound the conditional entropy
by the sum of those of the blocks given their own labels
and the $`r`$ extra labels on either side, plus the trivial
alphabet bound for the omitted pieces. Taking weighted
expectation, stationarity gives the limsup at most
```math
       b^{-1}\mathbb E\big[p H_\nu(X_{[1,b]}\mid
                                  L(X_{[1-r,b+r]}))\big].
```
As $`r\to\infty`$ the expectation is at most $`\log m`$ in
the limit, by conditional entropy convergence for the finite
block. Then let $`b\to\infty`$.

Apply a fixed map $`F`$ with
confusable fibers to disjoint equal blocks in a long interval.
The total entropy loss under $`\nu`$ is at most the conditional
entropy in (D) plus $`(\log 2)/p`$, by (B). On the other hand for a family of
disjoint blocks $`J`$ the chain rule bounds the entropy loss
below by
```math
     \sum_J H_\nu(X_J\mid X_{\mathbb Z\setminus J},F(X_J)).
```
Indeed condition each summand on all other letters, which
determine all the other outputs. Multiply by $`p`$ and take
expectations in the stationary law. For equally sized blocks
the summands have equal weighted expectation, so it is zero
by (D) on taking a growing interval tiled by the blocks.
Merge just one pair of distinct confusable words at a time
as the map $`F`$. This proves that for almost every $`\mu`$ with $`p>0`$, the conditional
support on every finite interval given its outside under $`\nu`$
is independent.

### Matching the two tails

Keep the original stationary law of $`\mu`$ and iid labels,
without conditioning on activity. For this $`m`$, define
$`A(\ell)`$ to consist of the full words of positive conditional
mass jointly with event $`A`$ given labels $`\ell`$ under $`\mu`$.
There are at most $`m`$. They are atoms on every half-line
given its labels in the original $`\mu`$ law, by the marked-path
argument. Two retained words over finite modifications of the
labels agreeing outside an interval are equal or separated.
Indeed they have positive mass jointly with $`A`$ conditional
on the common outside labels, since the interior label patterns
have positive probabilities in the original law. Thus under
$`\nu`$ they have positive conditional mass at the same outside
output and the preceding separation applies.

This set, of size at most $`m`$, is transported by
time shift. We use the same $`m`$ throughout the argument.
The lists are measurable. First take the surviving branches of
the cylinder trees of conditional word mass at least $`1/m`$
under the original law. Order them lexicographically in a fixed
enumeration of positions and retain those with positive conditional
mass jointly with $`A`$. This latter mass can be below $`1/m`$.

Almost surely distinct members of $`A(\ell)`$ disagree arbitrarily
far to the left and right. Otherwise some pair has a first or
last disagreement. There are at most $`m^2`$ such locations and
their set has stationary law, so it is empty almost surely.
All these almost-sure assertions hold simultaneously for
every finite modification of $`\ell`$, with the same $`\mu`$.
Indeed replacing a fixed finite set of labels by prescribed
values preserves absolute continuity since the label law
given $`\mu`$ is iid of full support. There are only countably
many modifications.

Say two words match on the right if they agree from some position
onward, and similarly on the left. Almost surely the sets
$`A(\ell')`$ and $`A(\ell'')`$ for any two finite modifications
admit a unique bijection matching on the right, and one matching
on the left. We give the details, including a quantitative
form needed below.

At each cut $`t`$ record the finite set of indices of the right
tails of members of $`A(\ell)`$ in an enumeration of the atoms
of the conditional right half-line law given the labels there.
Use the same rule at every cut, ordering by decreasing mass
and breaking ties lexicographically from the cut. This is a
countably valued function of the random law and the labels.
Distinct members have different indices. By stationarity and
approximation by cylinder events, its value can be recovered,
with arbitrarily high probability, from the random law and
a bounded label window about $`t`$, of width independent of $`t`$.
Consequently a change of at most $`h`$ labels strictly to the
left of that window preserves the index set with probability
tending to one as the window grows. Here and below this is
uniform for **fixed** $`h`$ and predetermined positions and
new values, since each modified law has density at most
$`(\min\lambda)^{-h}`$ against the original one.

The half-line labels agree after the cut, so equality of index
sets gives a bijection with identical outputs after $`t`$.
Sending $`t\to+\infty`$ proves existence almost surely, and
uniqueness follows from infinitely many disagreements.
Reflection proves the left assertion. In particular the
right-matching bijection for a bounded number of prescribed
changes far to the left of a cut gives agreement **throughout**
the right half-line of that cut with probability tending to
one. The same holds on the left for changes far to the right.

### A graph on right tails

Consider all members of $`A(\ell')`$ over all finite modifications
$`\ell'`$ of $`\ell`$. Take their equivalence classes under
matching on the right. Every set $`A(\ell')`$ contains exactly
one representative of each class, so there are at most $`m`$.
Join two classes if there exist representatives which match
on the left, differ somewhere and are confusable everywhere.
This gives a simple graph $`\Gamma`$. A loop would contradict
the separation assertion for finite modifications. The definition
is invariant under any finite change of the reference labels.

Changing just the label at position zero to $`a`$ and matching
on the left gives a permutation $`\phi_a`$ of these classes.
For a class $`p`$, let $`x_p`$ be its representative over
$`\ell`$ and $`x_p^a`$ its left match over $`\ell^a`$, so
$`x_p^a`$ belongs to $`\phi_a(p)`$. We claim almost surely:
* Every $`\phi_a`$ is an automorphism of $`\Gamma`$.
* If $`p,q`$ are equal or adjacent and $`a\ne c`$, then
  confusable letters $`(x_p^a)_0,(x_q^c)_0`$ force
  $`\phi_a(p),\phi_c(q)`$ adjacent.

For equal $`p,q`$ the second assertion follows directly.
The modified representatives match on the left and have the
same labels away from zero. They are distinct since $`a\ne c`$.
For adjacent $`p,q`$ the following argument proves both assertions.

### Moving witnesses away from the changed label

For any integer $`b>0`$ and any edge $`p,q`$, seek witnesses
$`y_p,y_q`$ in the definition of that edge whose labels differ
from $`\ell`$ only in the interval
$`[-4b-K,-4b+K]`$, which agree with each other to the left
of this interval and agree respectively with $`x_p,x_q`$
to its right. With probability arbitrarily close to one such
witnesses exist simultaneously for all edges by taking $`K`$
large independently of $`b`$. Indeed without a size bound the
witnesses exist by definition, since all changes and the
two tail agreements have finite cutoffs. The graph is finite
and the law relative to the center $`-4b`$ is stationary.

Fix $`K`$ and let $`b\to\infty`$. For either $`i=p,q`$
and any new label $`a`$, let $`y_i^a`$ be the left match of
$`y_i`$ after also setting its label at zero to $`a`$. With
probability tending to one, simultaneously for all possible
witnesses within these bounds,
```math
 \begin{aligned}
     y_i^a &=y_i &&\text{on }(-\infty,-b],\\
     y_i^a &=x_i^a &&\text{on }[-2b,\infty).
 \end{aligned}
\tag{6}
```
For the first equality use the left-tail estimate above,
also for $`x_i^a,x_i`$. For the second, the right match of
$`x_i^a`$ over the modified labels of $`y_i^a`$ agrees with
$`x_i^a`$ from $`-2b`$ onwards, by the right-tail estimate.
It therefore agrees with $`y_i^a`$ on the overlap
$`[-2b,-b]`$ since $`y_i=x_i`$ there. Distinct retained atoms
over any one label sequence are distinguished on this overlap
with probability tending to one, by stationarity and infinitely
many right disagreements. Thus this right match must be
$`y_i^a`$. All estimates can be applied simultaneously by
a union bound, since there are only finitely many possible
modifications for fixed $`K`$, independently of $`b`$.

Now use label $`a`$ on the first witness and $`c`$ on the second.
The modified witnesses still match on the left and are distinct.
Indeed the original witnesses must differ in label somewhere,
since distinct representatives over identical labels cannot
match on the left. Such a difference is far to the left of
zero. The modified witnesses remain confusable everywhere if
the two indicated letters at zero are confusable, by (6) and
the common labels elsewhere to the right of $`-b`$.
Their right classes are $`\phi_a(p),\phi_c(q)`$, proving the
edge assertion with arbitrarily high probability and hence
almost surely. When $`a=c`$ the middle letters are automatically
confusable. Thus $`\phi_a`$ preserves edges and is an
automorphism. This proves the claims.

### The contradiction

Apply the [four-cycle argument](type-endpoint.md#lifting-a-four-cycle)
to the four permutations, with the middle letter for
$`(\phi_a(p),p)`$ given by $`(x_p^a)_0`$.
The two claims are exactly its hypotheses. It excludes both
endpoints at zero in every retained atom, since trying label
$`a=\ell_0`$ leaves the representative unchanged. Letting
$`m\to\infty`$ covers the active paths up to a null set by
conditional atomicity. Thus almost surely on active paths
endpoints are absent at every time, contradicting (4).
This proves (A).

## State distributions by reweighting

We deduce (S) from (A), using a change of probability that
preserves (1). The key is to reward the largest possible
number of visits to a list of states without requiring
unambiguous acceptance.

For each cut $`i`$ select a state of maximum probability under
the original law $`\mu_n`$ and the given path choices. For
each word $`u`$ in the code write $`h(u)`$ for the maximum
number of visits to selected states along any accepting
path for $`u`$. Choose such a maximizing path for each word,
breaking ties arbitrarily. Thus $`\mathbb E_{\mu_n}h/n`$ is
at least the left side of (S). Write $`N(u)`$ for the number
of endpoints, $`q(u)=\lambda^{\otimes n}(L(u))`$, and put
```math
 \begin{aligned}
  \nu_n(u)&=Z^{-1}q(u)\exp(sN(u)+t h(u)),\\
  Z&=\sum_{u\in C_n}q(u)\exp(sN(u)+t h(u)).
 \end{aligned}
```
Take $`s,t>0`$ tending to zero as follows. Put
$`D_n=\sum_u\mu_n(u)\log(\mu_n(u)/q(u))=o(n)`$
by (1) and the injectivity of labels. First choose $`s\to0`$
slowly enough that $`D_n=o(ns)`$. Then take
```math
 \frac{t}{s}=\left(\frac{D_n}{ns}
     +\left|\frac{\mathbb E_{\mu_n}N}{n}-\beta\right|
     +\frac{\log B(s)-s\beta}{s}+\frac1n\right)^{1/2}=o(1),
```
using the one-sided derivative in the proof of (C). All three
error terms before $`1/n`$ are nonnegative and $`o(t/s)`$.

By nonnegativity of relative entropy against $`\nu_n`$, and
then against the normalized tilt using just $`sN`$, we have
```math
  sn\beta+t\mathbb E_{\mu_n}h-o(nt)
       \le\log Z\le n\log B(s)+t\mathbb E_{\nu_n}h.
```
The upper bound uses (C) for all coordinates. This gives
$`\mathbb E_{\nu_n}h\ge\mathbb E_{\mu_n}h-o(n)`$.

Moreover the divergence of its labels from the product law is
```math
            D'_n=s\mathbb E_{\nu_n}N+t\mathbb E_{\nu_n}h-\log Z
                      =o(n).
```
Nonnegativity of $`D'_n`$ and the lower bound on $`\log Z`$
give $`\mathbb E_{\nu_n}N/n\ge\beta-o(1)`$.
For the reverse inequality use
$`z\mathbb E_{\nu_n}N\le n\log B(z)+D'_n`$
by (C) with $`z>0`$ fixed. Take the limsup and then
$`z\downarrow0`$. Thus $`\nu_n`$ satisfies (1).

For a fixed cut let $`E_i`$ be the event that the chosen
maximizing path visits its selected state at this cut.
For each prefix $`v`$ reaching that state define
$`\rho_L(v)`$ by the same product of label weights and
exponentials as in $`Z`$, but counting only endpoints
in $`v`$ and the maximum visits on paths to this state.
Define $`\rho_R(w)`$ analogously on suffixes from the state.
Count the visit at the cut only on the left, and assign zero
to infeasible strings. Let $`Z_L,Z_R`$ be their respective sums.

Any two such partial paths can be spliced at the selected
state. Hence for every pair of half-words
```math
                 \nu_n(v,w)\ge\rho_L(v)\rho_R(w)/Z,
```
with equality on $`E_i`$. Indeed both halves of any maximizing
path through the state must maximize their own visit counts.
For positive-probability events $`E_i`$, bounding each marginal
below by summing the last inequality gives, on $`E_i`$,
```math
                 j_i(X)\le \log\frac Z{Z_L Z_R}
                              \le-\log\nu_n(E_i),
```
where the information density is now taken under $`\nu_n`$.
For any fixed $`M>0`$, the mean of $`\nu_n(E_i)`$ over cuts
is thus at most
```math
                e^{-M}+\frac1n\sum_i \nu_n(j_i\le M).
```
Apply (A) and send $`M\to\infty`$.
This mean is $`\mathbb E_{\nu_n}h/n`$, proving (S).

Neither obstruction rules out unrestricted code families.
The argument gives no quantitative divergence rate and makes
no assertion about any particular cut.

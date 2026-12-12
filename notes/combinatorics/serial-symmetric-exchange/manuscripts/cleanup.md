# Finishing a family with small supports

Use the notation of [the exchange family theorem](pending.md). At the
last case of a nontrivial call every column $`c\in V`$ has an assigned
test $`P`$ or $`Q`$ and, in that test, an inclusion-minimal set $`D_c`$ with
```math
 D_c\subseteq S,\qquad |D_c|\le\lambda s,\qquad
 c\in\operatorname{cl}_{N_P}(U+D_c)
 \quad\text{or respectively}\quad
 c\in\operatorname{cl}_{N_Q}(U+D_c).
```
We call this the original assignment. Here $`s=|S|\ge b^{3200}`$,
$`p\le d`$ and every proper flat of $`L_P|S`$ and $`L_Q|S`$ has at most
$`\lambda s`$ rows.

We show that these conditions suffice to finish a full path of length
$`k`$. Recall that for every $`R'\subseteq S`$ and every partition
$`V=V_P+V_Q`$,
```math
 r_{N_P/(U+(S-R'))}(V_P)+r_{N_Q/(U+(S-R'))}(V_Q)
 \ \ge\ |R'|-t-p-1 . \tag{1}
```
This is the [projected rank bound](pending.md#the-two-projections).
We use it after selecting several small column sets. The first selections
use the original assignment. The last uses a new assignment obtained
after fixing the pending choices.

## Fixing the pending rows

Choose a pending tuple $`T`$ giving feasible paths for a set of at
least $`s/2`$ rows. The average charge before fixing the tuple is at most
$`1/4`$. At each of its at most $`d`$ coordinates minimize an estimate
of conditional average charge with error at most $`\zeta/2`$, by
[the estimation procedure](pending.md#deterministic-operations-in-the-recursion).
The final average is at most $`1/4+d\zeta<1/2`$.

We first reduce the list of columns whose sets $`D_c`$ must be tracked.
For each $`x\in S`$ select in $`N_Q/U`$ a basis of the originally $`P`$
columns with $`x\in D_c`$. Do the same with $`P,Q`$ interchanged.
Their union $`C_*`$ has size at most $`2s^2`$, since $`S+U`$ spans in
both tests. Until the final rank argument it suffices to make the
selections and density estimates for these columns alone.

Among the successful rows choose a set $`S_0`$ with
```math
 s_0=|S_0|=b^{2400}
```
in which every $`D_c`$ for $`c\in C_*`$ and every proper flat of $`L_P|S,L_Q|S`$ has
density at most $`\lambda_0=b^{-880}`$. Here and below a set's
density in another is the fraction of the latter covered by it.
We first describe a deterministic construction.

Keep any $`2^a s_0`$ successful rows with $`a`$ as large as possible.
These are at least $`s/4`$ rows, so each specified density is at most
$`4\lambda`$. Split into blocks of size $`s_0`$, then repeatedly merge
pairs of equal blocks into new blocks of size $`s_0`$. At a merge,
choose one row from each of $`s_0`$ disjoint pairs, with density error
at most $`b^{-900}`$ from the union for all the specified sets.
The total error is at most $`a b^{-900}`$, sufficient since $`a\le b`$.

To see how to choose, include the sets $`D_c`$ for $`c\in C_*`$ and all flats of both
restrictions to the union. This covers the traces of the original
flats, and at most $`2s^2+2(2s_0+1)^{d+2}`$ sets are needed. They can all
be listed using spanning sets of size at most $`d+1`$ for the flats.
For independent fair choices from the pairs, the probability of
missing the target precision at one set is at most
$`2\exp(-2s_0 b^{-1800})`$ by the exponential moment bound from
the estimation procedure, which applies also to independent
indicators of different means. The expected number of errors is
less than one. Choose one row at a time minimizing the conditional
expectation, using binomial probabilities for the remaining pairs
with exactly one member in each set, as the other pairs give fixed
contributions.

For each $`x\in S_0`$, in $`N_Q/(U+(S-S_0))`$ select a basis of all
originally $`P`$ columns in $`C_*`$ with $`x\in D_c`$. Do the same
with $`P,Q`$ interchanged. Write $`C_0`$ for the union of these bases. Since $`S+U`$
spans in both tests, $`|C_0|\le 2s_0^2`$. We will enumerate histories
using only rows in $`S_0`$ and columns in $`C_0`$.

At stage $`i`$ let $`X_i,Y_i`$ be the additional rows and columns
fixed so far, of equal size at most $`i`$, and let $`S_i`$ be the current row pool.
For every $`x\in S_i`$ we have a path to
```math
 (X+T+X_i+x,\ Y+Y_i).
```
Initially $`X_0=Y_0=\varnothing`$. In each test use the matroid
```math
 N_P^i=N_P/\big((U-T)+(S-(S_i+X_i))+Y_i\big)
```
and similarly $`N_Q^i`$. In each, every $`S_i-x`$ is a basis, since the
contracted set together with $`S_i-x`$ is the basis certifying that
path. The rows of $`T+X_i`$ are retained outside this basis.

Use the [two partitions](exchange-families.md#the-projected-pair) of
$`S_i`$ for each $`c\in C_0-Y_i`$. In each test two distinct rows $`x,y`$ are
in different classes precisely when $`S_i-x-y+c`$ is a basis. These
partitions exist by the circuit property of $`S_i`$, with no restriction
on the number of classes.

Put
```math
 \delta=b^{-16},\qquad \beta=b^{-80},\qquad m=b^{320},
 \qquad \epsilon=b^{-100}.
```
Say $`c`$ is dense at this stage if neither partition has a class of
size at least $`(1-\delta)|S_i|`$. For a dense column there are two possible
changes. Name its original test first for this description.

* If a class of the first partition has at least $`|S_i|/4`$ rows,
  keep only that class minus $`D_c`$ as $`S_{i+1}`$, with $`X_i,Y_i`$
  unchanged. Use the largest class, breaking ties by a fixed order.
* Otherwise take a row $`x\in S_i`$ whose second class has size at most
  $`|S_i|/2`$. Add $`x,c`$ to $`X_i,Y_i`$ respectively. For $`S_{i+1}`$ take
  **all** rows separated from $`x`$ in both partitions except the rows
  of $`D_c`$. From the path with varying row $`x`$ we can append any such
  row and $`c`$, preserving the path invariant.

Thus a change is specified by the column and, in the second case,
one row. We verify the size bounds and specify how to choose $`x`$ below.

## Selecting columns before the changes

Form a family of subsets of $`S_0`$. Include the traces of $`D_c`$, $`c\in C_*`$, and
all flats of $`L_P|S_0,L_Q|S_0`$. Include all pools $`S_i`$ and
all classes of all unused columns of $`C_0`$ in both current partitions, over
all possible histories of the indicated changes through $`2d`$ steps.
There are at most $`(2E)^{10d+8}`$ sets, since a history is specified
by its sequence of row and column labels, and a flat by at most $`d+1`$
spanning labels.

Choose $`H\subseteq S_0`$ of size $`m`$ such that, for each such set $`F`$,
```math
 \left|\frac{|H\cap F|}{m}-\frac{|F|}{s_0}\right|\le\epsilon.
```
Indeed with independent uniform draws the probability of a collision
is at most $`m^2/(2s_0)`$. The [exponential moment estimate](pending.md#deterministic-operations-in-the-recursion)
bounds the failure probability at one set by $`2\exp(-2m\epsilon^2)`$.
The sum of these bounds over all sets plus the collision bound is
less than $`1/4`$ by the choices of $`b,m,\epsilon,s_0`$.
Use conditional expectations as
before on the number of failures plus the number of colliding pairs.
The expected contribution of each pair is immediate, and each set
again uses a binomial distribution for the remaining draws.

For each $`x\in H`$, in the matroid $`N_Q/(U+(S-H))`$ select a basis of
the set of **originally** $`P`$ columns in $`C_0`$ with $`x\in D_c`$. Do the same
with $`P,Q`$ interchanged. The union $`C`$ of the selected columns has
size at most $`2m^2`$ since $`S+U`$ spans both matroids. Each basis selected
at $`x`$ spans **all** columns of its original type in $`V`$ with $`x\in D_c`$
in this projection. Indeed the basis on $`S`$ was among the candidates on
$`S_0`$, whose basis in turn was among the candidates on $`H`$. Spanning
persists upon the successive contractions of $`S-S_0`$ and $`S_0-H`$.
For now we work only with $`C`$.

## Reducing the ranks of the pending tuple

As long as some $`c\in C-Y_i`$ is dense, perform the corresponding
change above. In the second case choose $`x`$ outside all $`D_e`$
for $`e\in C`$. Through $`2d`$ changes we have
```math
 |S_i|\ge 8^{-i}s_0\ge\beta s_0,\qquad
 \left|S_0\cap\bigcup_{e\in C} D_e\right|\le 2m^2\lambda_0 s_0
 \le (\delta/32)|S_i|.
```
Indeed the second bound follows from the first. For the induction,
in the second case at least $`\delta|S_i|`$ rows have second class of
size at most $`|S_i|/2`$, by density. Thus $`x`$ exists. At least
$`|S_i|/4`$ rows differ from it in both classes, since every first
class has size less than $`|S_i|/4`$. In either case we keep at least
$`|S_i|/8`$ rows after excluding $`D_c`$.

There are at most $`2p`$ changes. Consider the sum of the ranks of $`T`$
in $`N_P^i,N_Q^i`$, initially at most $`2p`$. Consider the original test
for $`c`$ and contract $`S_i\cap D_c`$. The column $`c`$ now lies in the
closure of $`T`$. Indeed $`U-T`$ and every element of $`D_c`$ have been
contracted since $`X_i`$ misses $`D_c`$. The column is still a nonloop,
as at least two classes survive by density and the size bound on
$`S_i\cap D_c`$.

Contracting $`c`$ at this point would lower the rank of $`T`$ by one.
In the second case we do contract $`c`$ and some more rows, since
$`S_i\cap D_c`$ misses $`x`$ and $`S_{i+1}`$. In the first case we
contract the remaining rows outside $`S_{i+1}`$. Now $`c`$ is a loop,
since the surviving rows lie in a single class. Thus contracting
$`c`$ as well would have no further effect on ranks. In either case
the rank of $`T`$ drops by at least one in this test, and it cannot
increase in the other test. This also rules out another dense column
after $`2p`$ changes.

At termination let $`H'=H\cap S_i`$, $`s'=|H'|`$. Then $`s'\ge\beta m/2`$.
In some test each remaining $`c\in C-Y_i`$ has a class containing all
but at most $`2\delta s'`$ rows of $`H'`$, by the two approximation bounds
on $`S_i`$ and that class and $`\epsilon\le\beta\delta/4`$. Give each such
column a **current** type $`P`$ or $`Q`$ according to this test, with
exception set $`D'_c`$ the rows of $`H'`$ outside its chosen class.

## A common set for the two acyclic graphs

Contract $`S_i-H'`$ in $`N_P^i,N_Q^i`$. In both resulting matroids
$`H'`$ is a spanning circuit, with partitions just restricted to $`H'`$.
Use the [construction of blocks and acyclic graphs](exchange-families.md#blocks-and-acyclic-graphs)
on $`H'`$ with columns $`C-Y_i`$, current types and exceptions, and parameters
```math
 H_0=b^4,\qquad L_0=\lceil 2\delta s'\rceil,\qquad
 v=4H_0^2 L_0+1.
```
The construction only needs the circuit property, partitions and bounds
$`|D'_c|\le L_0`$, $`s'\ge64 kH_0^2 L_0`$. The latter holds since
$`L_0\le 3\delta s'`$. If a block has at least $`k`$ markers, the reverse
deletions finish the path, truncating as necessary. Otherwise there
are $`v`$ blocks of each type, with pairwise disjoint row sets of size
at most $`k`$. Their graphs are acyclic.

Choose $`J\subseteq H'`$ of size $`H_0`$ outside the block rows, satisfying
both of the following requirements.

* At most $`v/2`$ pairs of a block and a row of $`J`$ have that row excluded
  from the block graph by a marker exception.
* Every $`D_c`$ for $`c\in C_*`$ and every proper flat of $`L_P|S,L_Q|S`$ meets
  $`J`$ in fewer than $`b`$ rows.

Indeed take a uniform sample without replacement from the at least
$`s'/2`$ available rows. The expected number of excluded pairs is at most
$`4vkL_0H_0/s'<v/8`$. Each set in the second requirement contains at most
$`(\lambda_0+\epsilon)m`$ points of $`H`$, hence a fraction at most
$`8\epsilon/\beta`$ of the available rows. The probability of at least
$`b`$ hits on a given set is at most
```math
 \binom{H_0}b (8\epsilon/\beta)^b
 \le (8b^4 b^{-20})^b.
```
Summed over at most $`(2E)^{10d+8}`$ sets this is less than $`1/4`$,
since $`b\ge 2^{20} k^2\log_2(2E)`$ and $`d\ge1`$.

Repeat the [second column selection](exchange-families.md#two-graphs-on-the-same-rows)
on $`J`$. For each $`x\in J`$ take a basis in $`N_Q^i/(S_i-J)`$ of all
current type $`P`$ columns $`c`$ with $`x\in D'_c`$, and similarly with
$`P,Q`$ reversed. At most $`H_0^2`$ columns of each type are selected.
For each type choose a block whose graph contains $`J`$ and whose rows
avoid every selected exception set of that type. At most
$`v/2+H_0^2 L_0<v`$ blocks of each type are ruled out. Denote the
chosen blocks' marker sets by $`F_P,F_Q`$. The selected columns are
available as witnesses in the corresponding graphs.

Restrict the two graphs to $`J`$. A path on more than $`k^2+1`$ vertices
gives at least $`k-1`$ further steps by the
[path lifting argument](exchange-families.md#lifting-a-long-path),
which again uses only the circuit and support rules and acyclicity.
Every such step lifts to the original pair by the definition of
$`N_P^i,N_Q^i`$ and the preceding path invariant. Otherwise partition
$`J`$ by the two longest path lengths starting at a vertex, counting
vertices. Both graphs are acyclic, so a largest part $`R_0`$ has no
internal arcs in either and
```math
 |R_0|\ge \frac{H_0}{(k^2+1)^2}\ge b^2.
```

For each $`c\in C`$ choose one test in which the following inclusion holds,
where $`Z_P=Y_i+F_Q`$ and $`Z_Q=Y_i+F_P`$ have size at most $`2d+k`$,
```math
 c\in\operatorname{cl}_{N_P}(U+(S-R_0)+Z_P)
 \quad\text{or}\quad
 c\in\operatorname{cl}_{N_Q}(U+(S-R_0)+Z_Q). \tag{2}
```
Both hold if $`c\in Y_i`$. For a current type $`P`$ column, if $`D'_c`$
misses $`R_0`$ then $`c`$ is a loop of $`N_P^i/(S_i-R_0)`$ by the support
rule, giving the first inclusion. Otherwise take $`x\in R_0\cap D'_c`$.
Every column in the second selection at $`x`$ for type $`P`$ has no support
on $`R_0`$ in the opposite test at the chosen type $`P`$ block basis,
since there is no arc from $`x`$ inside $`R_0`$. These columns therefore
lie in the closure in $`N_Q^i`$ of $`(S_i-R_0)+F_P`$. They span $`c`$ after
contracting $`S_i-J\subseteq S_i-R_0`$, so $`c`$ lies in the same closure.
This gives the second inclusion upon lifting the contractions. The
other current type is symmetric.

## Recovering the rank bound for all columns

In $`N_P/(U+(S-R_0))`$, take a basis of the set of originally $`P`$
columns in $`C`$ given the $`P`$ inclusion in (2). Its size is at most
$`|Z_P|`$ by that inclusion. Similarly take a basis on the $`Q`$ side.
From $`R_0`$ remove the original exception sets $`D_c`$ of the columns in
these two bases. The remaining set $`R'`$ has size at least
```math
 b^2-2(k+2d)b,
```
since $`R_0\subseteq J`$.

In fact every originally $`P`$ column in $`C`$ given the $`P`$ inclusion
has $`D_c\cap R'=\varnothing`$. For such a $`c`$, in $`N_P/U`$ both $`D_c`$
and $`S-R'`$ span $`c`$, the latter by the basis choice and the deletion
of its exceptions. The set $`R'-D_c`$ spans $`L_P|S`$, since it has at
least $`b`$ rows in $`J`$ and no proper flat does. Thus
$`(S-R')\cup D_c`$ is independent in $`(N_P/U)|S=(L_P|S)^*`$.
An independent set has a unique minimal subset spanning any specified
element of its closure, by the fundamental circuit property. Therefore
$`D_c\subseteq S-R'`$. The same conclusion holds for originally $`Q`$
columns given the $`Q`$ inclusion.

Now let $`c`$ be **any** originally $`P`$ column of $`V`$. If $`D_c`$ misses
$`R'`$, put $`c`$ in $`V_P`$. It is a loop of $`N_P/(U+(S-R'))`$. Otherwise
take $`x\in D_c\cap R'`$. Every column selected at $`x`$ for originally
$`P`$ columns in the selection on $`H`$ was included in $`C`$
and has its original exception set meeting $`R'`$. Thus all were given
the $`Q`$ inclusion in (2). Since they span $`c`$ in $`N_Q/(U+(S-H))`$
and $`R'\subseteq H`$, we have
```math
 c\in\operatorname{cl}_{N_Q}(U+(S-R')+Z_Q).
```
Put $`c`$ in $`V_Q`$. Treat originally $`Q`$ columns symmetrically. The
resulting partition of $`V`$ gives
```math
 |R'|\le |Z_P|+|Z_Q|+t+p+1\le2(k+2d)+k+d+1
```
by (1), contrary to the lower bound. This completes the construction.

## Running time

For $`J`$, use the number of excluded pairs times $`2/v`$ plus the number
of violated set requirements. Its expectation is less than one. The
conditional expectations after each choice are computable by direct
counting, using hypergeometric probabilities for the remaining draws.
For the flat requirements list the proper flats on $`S_0`$, since all
traces needed are proper there by the density bound, and every such
flat is itself the trace of a proper flat on $`S`$. Thus this procedure
constructs $`J`$ deterministically.

The initial family gives $`n\ge E\ge (2/\tau)^{2(d+1)}`$. The number of histories and all the lists
above are bounded by a polynomial in $`n`$ times $`s_0^{O(d+1)}`$, which
is polynomial in $`n`$ by this inequality. Indeed histories only use
the $`s_0`$ rows and at most $`2s_0^2`$ columns from the preliminary
selection, and each determines its successive pools. Exact conditional
expectations use polynomial bit lengths. Ranks, closures and partitions
are computable by polynomially many independence queries using the
standard rank formulas for contractions and duals. The construction
of blocks and paths uses the
[polynomial graph procedures](exchange-families.md#implementation).

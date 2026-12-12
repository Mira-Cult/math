# Five points in each generator, allowing all intersections of a linear list

[Back to the collection overview](../README.md)


For this case of Frankl's union-closed sets conjecture we use the
[disjoint-pair inequality and projection](linear-triples.md) and
[conditional product comparison](local-product.md), with an
[exact rational check](../code/README.md#three-occurrences-at-small-sizes).
We remove the girth assumption in the size-five case at a small cost
to the frequency bound. We continue the equation numbering of
the disjoint-pair argument.

**Claim.** If each generator has size five, each point belongs to three
generators and the list is linear, every point belongs to more than
$`0.5003`$ of the distinct unions under ordinary counting, including the
empty union.

In the incidence hypergraph fix an edge $`E`$. Projecting away $`E`$ turns
the other edges meeting $`E`$ into three lists of four pairs each, one
list $`P_i`$ for each $`i\in E`$. Pairs within a list are disjoint. Keep
the other edges intact. Recall $`\mathcal U_T`$, for $`T\subseteq E`$,
consists of unions using the intact edges and the lists indexed by
$`T`$. Write $`N_T=|\mathcal U_T|`$ and $`V_T`$ for the number of these
unions containing a pair from every retained list. Thus $`N_E`$ counts
states of the original hypergraph containing $`E`$, and for proper $`T`$
the count meeting $`E`$ exactly in $`T`$ is $`V_T`$. Write $`N_j,V_j`$ for
the counts with $`T=\{j\}`$. Use $`n_{ij}`$ for the number of common
vertices of the pairs in lists $`P_i,P_j`$, i.e., the size of the
intersection of their unions.

We give the exact inequalities verified by the accompanying rational
certificates. The largest individual check uses two lists of at most
four disjoint sets each. We use (1) of [the earlier argument](linear-triples.md#six-points-in-each-generator) at
$`\lambda=29/100`$ throughout.

## Counts for one list

In a hypergraph distinguish a list of four nonempty mutually disjoint
edges, each a pair or a singleton, and keep any fixed additional edges.
Use labelled edges, as two singleton projections could coincide.
A contained edge is active. A distinguished edge is bad if active and
some endpoint has no other active edge through it. Otherwise an active
distinguished edge is good. When a subcollection of the list is
retained, a state counted with the whole list remains possible exactly
when all its bad edges are retained. Indeed other supports of any
endpoint of a distinguished edge must lie outside this list.
We may throughout also require some edge from a fixed additional
list to be active.

There are two types of distinguished edges, type $`0`$ for pairs and
type $`1`$ for singletons. Suppose $`s`$ are singletons. Record the counts
of good and bad edges of each type. Let $`U`$ indicate no active
distinguished edge and $`D`$ no bad distinguished edge. For a type $`k`$
with $`m`$ distinguished edges use $`h,j`$ for its good and bad counts and
$`z,w`$ for the other type with $`n=4-m`$ distinguished edges.
In the certificates the following functions carry indices $`k,i,a`$,
where invalid binomial coefficients, including negative upper indices,
are zero.
```math
\begin{aligned}
 D_{kia}&=1_{h=i}\big(a1_{j=a}-(m-i-a+1)1_{j=a-1}\big),\\
 S_{kia}&=1_{z+w=a}\big((m-i+1)1_{h+j=i-1}-L1_{h+j=i}\big),\\
 R_{kia}(r)&=\binom{n-w}{a-w}\left(
    (1-r)j\binom{m-j}{i-j}-rh\binom{m-j-1}{i-j-1}\right),
\end{aligned}
```
where $`L=3i-j`$ for pairs and $`L=i`$ for singletons.

The sums of $`D_{kia}`$ for $`a\ge1`$ and $`S_{kia}`$ for $`i\ge1`$ over
all states are nonpositive. For $`D_{kia}`$ choose one of $`a`$ bad edges
and delete all of its endpoints with no other support. No other active
edge is destroyed. The image has $`i`$ good and $`a-1`$ bad edges in that
type. The chosen edge is now inactive, so there are at most $`m-i-a+1`$
choices to restore the input. For $`S_{kia}`$ complete any inactive
distinguished edge of the given type when $`i-1`$ are active. The count
of active edges of the other type is unchanged. Each active pair in
the output allows three possible proper subsets before completion,
or at most two if bad, since its unsupported endpoint could not
already have been present. A singleton allows only one. Both operations
preserve the possible extra requirement of an active edge from a fixed
additional list.

For $`R_{kia}(r)`$ sum, over subcollections keeping $`i`$ distinguished
edges of the given type and $`a`$ of the other, the bad count minus $`r`$
times the active count of retained edges of the given type, summed
over all states in each resulting family. This equals the sum of
$`R_{kia}(r)`$ over states of the full family. Indeed every bad edge must
have been retained and any good edge being counted must also have been
retained. These counting rules are implemented by `component`.

We use the conditional product comparison with uniform counting, also
with the possible extra increasing requirement. In this latter case
the tilt on the product space is multiplied by another increasing
indicator. Conditional on an edge active, an endpoint's other supports
can be tested by looking for their remaining bits in a fair independent
sample, with forced bits present. The success events for different
endpoints are increasing, so joint success has probability at least
the product of the lower bounds. At any one endpoint the other bits
of different supports are disjoint by linearity, even after projection.

## Removing the four pairs of a root vertex

Fix $`i\in E`$ and consider one distinguished pair $`f=\{v,v'\}`$ from
$`P_i`$. When another edge at $`v`$ originally met $`E`$, write this as
a contact at $`v`$. Denote the number by $`s`$ and use $`t`$ for the count
at $`v'`$. Each lies between zero and two by linearity. Set
```math
b_f=0.2357-0.019(s+t),\qquad a_f=1-b_f.
```
We prove
```math
N_{E\setminus\{i\}}\ge N_E\prod_{f\in P_i}a_f.              \tag{18}
```

For $`R\subseteq P_i`$ let $`M(R)`$ count states retaining $`R`$ from
$`P_i`$, with everything else of $`\mathcal U_E`$ retained. To prove
(18), it suffices for each fixed $`f`$ that
```math
\sum_{R\subseteq P_i\setminus\{f\}}
 \frac{\prod_{g\in R}a_g}{\binom3{|R|}}
 \big[M(R\cup\{f\})-M(R)-b_f M(R\cup\{f\})\big]\le0.      \tag{19}
```
Indeed remove the four pairs in uniform random order. When removing
$`f`$ let $`R`$ be the pairs left after this step. Multiply the difference
$`M(R)-a_f M(R\cup\{f\})`$ by $`\prod_{g\in R}a_g`$. The four terms
telescope to the difference in (18), and the probability of each $`R`$
for this $`f`$ is $`1/(4\binom3{|R|})`$.

### Two lists at a pair

Fix $`f,R`$ in (19) and abbreviate $`b=b_f`$. Force $`f`$ active and
project away its endpoints. Denote the resulting family by $`\mathcal C`$
and use probabilities uniform in $`\mathcal C`$. Since $`f`$ covers its
endpoints, these projected states are all unions of the projected
edges. The other four original edges through $`v`$ give a list of
$`4-s`$ disjoint pairs and $`s`$ singletons, mutually disjoint. The
analogous list through $`v'`$ has $`t`$ singletons. The lists can overlap.

Let $`D_v`$ mean no active edge on the list from $`v`$, and $`B_v`$ mean
the state is still possible when that list is removed. Thus $`D_v`$
implies $`B_v`$. Write $`Y`$ for the event that both lists can be removed
together. Use the following probabilities, with the same conventions
at $`v'`$.
```math
u_v=\Pr(D_v),\quad d_v=\Pr(B_v),\quad x_v=\Pr(D_v\cap B_{v'}),
 \quad w=\Pr(D_v\cap D_{v'}),\quad y=\Pr(Y).
```
The two counts of interest, divided by $`|\mathcal C|`$, are
```math
\begin{gathered}
Q=\frac{M(R\cup\{f\})-M(R)}{|\mathcal C|}=u_v+u_{v'}-w,\\
 P=\frac{M(R\cup\{f\})}{|\mathcal C|}
    =1+d_v+d_{v'}+y-x_v-x_{v'}.
\end{gathered} \tag{20}
```
Indeed a state is lost precisely if the active pair is bad. Every
state can have the pair added. For a fixed projection one may omit
$`v`$ and keep $`v'`$ exactly on $`B_v\setminus D_{v'}`$, and omit both
on $`Y`$. We do not need $`Y=B_v\cap B_{v'}`$.

Put
```math
(A_0,A_1,A_2)=(0.1734,0.1414,0.1153),\qquad
 (H_0,H_1,H_2)=(0.173,0.141,0.115).
```
By (1) on $`\mathcal C`$ and the subfamily $`B_v`$, both restricted to
$`D_{v'}^c`$, we have
```math
u_v-w\le A_s(1-u_{v'})+H_s(d_v-x_{v'}).                       \tag{21}
```
Indeed $`D_{v'}^c`$ is increasing, so union closure and preservation
under adding distinguished edges hold on this restriction. The
linear estimate used here is
```math
(3/4)^{4-s}2^{-0.71s}X^{0.71}Z^{0.29}\le A_s X+H_s Z,
```
verified by raising the weighted arithmetic-geometric mean constants
to the hundredth power.

Let $`C=0.0175`$. For the list from $`v`$, count $`U,D`$ first in
$`\mathcal C`$ and then in the family with the opposite list removed,
namely $`B_{v'}`$. Call these counts full and restricted. For each use
the function indicated below.
```math
F=A_s+(1-A_t)U-(2b-H_s+C)D,
 \qquad G=C+(2b-H_t)U-bD.
```
The sums of $`F`$ over $`\mathcal C`$ and $`G`$ over $`B_{v'}`$, added and
divided by $`|\mathcal C|`$, equal
```math
A_s+(1-A_t)u_v-(2b-H_s+C)d_v+
      Cd_{v'}+(2b-H_t)x_v-by.
```
Here $`D`$ in the restricted count means the state belongs to $`Y`$.
Averaging this expression and the one at $`v'`$ bounds
$`Q-b(P-1)`$ from above by (20) and (21).

### Averaging the counts

We verify that after weighting by the coefficients of (19), the full
and restricted sums at $`v`$ together are at most $`K_{st}`$ times the
weighted sum of $`|\mathcal C|`$, for constants satisfying
$`K_{st}+K_{ts}\le2b`$. This proves (19) by the previous bound.

For this purpose the $`D_{kia}`$ and $`S_{kia}`$ inequalities apply in
each of the two counts individually. For $`R_{kia}(r)`$ take
$`r=0.5605`$ for pairs and $`r=0.34`$ for singletons. We claim its
weighted full sum is nonpositive, and the same holds for the sum
of its weighted full and restricted sums.

Fix the subcollection of the list from $`v`$ in the interpretation
of $`R_{kia}`$ and one retained edge $`g`$ of type $`k`$ in it. Use a
random subset $`R`$ of the other three pairs from $`i`$ with probability
proportional to the coefficient in (19). Independently let $`J`$
specify whether to keep the opposite list from $`v'`$. Take $`J=1`$
for the full sum and a fair bit for the two sums together.

For an endpoint $`x`$ of $`g`$ the other four original supports can
fail the product test with probability bounded by
```math
q_x=(3/4)^4
  \prod_{L\text{ affecting }x}
  \begin{cases}2/3 & L=1,\\4/3 & L=0.\end{cases}              \tag{22}
```
The bits $`L`$ that occur are at most one membership bit of $`R`$ and
possibly $`J`$. Indeed if $`x`$ is on one of these lists, its corresponding
support is shortened to a pair or singleton when kept, giving failure
probability at most $`1/2`$, or lost entirely otherwise. The two
possible supports are different, since the unique original edge
through $`i,v'`$ contains $`v`$. No other edge through $`x`$ is lost.
The other distinguished edges of the list from $`v`$ are disjoint
from $`g`$. Thus the conditional bad fraction on active $`g`$ is at
most $`q_x`$ for a singleton, or $`1-(1-q_x)(1-q_{x'})`$ for a pair.
The same count inequality holds trivially if no state contains $`g`$.

This upper bound is decreasing in $`R,J`$. The number of states
containing $`g`$ is increasing, since keeping more edges only adds
possible unions. The two functions have nonpositive covariance.
To see this, the law on $`R`$ is obtained by drawing a uniform parameter
$`p`$ on $`[0,1]`$, retaining the three pairs independently with probability
$`p`$, then tilting by $`\prod_{g\in R}a_g`$. Indeed the integral of
$`p^l(1-p)^{3-l}`$ is $`1/(4\binom3l)`$. Given $`p`$ under the tilt, the
bits remain independent with probabilities $`a_g p/(1-p+a_g p)`$
increasing in $`p`$. The covariance assertion follows first conditionally
and then by monotonicity in $`p`$.

The mean of the decreasing bound can only increase if all $`a_g`$ are
reduced to $`0.7643`$, since the original law is obtained from this
one by an increasing tilt. We can also take $`J`$ fair. Averaging first
over $`J`$ removes its factor in each $`q_x`$, and for a pair we may use
the two averaged $`q`$ values as an upper bound by nonnegative covariance.
Now each averaged value is $`(3/4)^4`$ or $`(3/4)^3(1-L/2)`$ for one
bit $`L`$ of $`R`$. Summing over the eight choices of $`R`$ gives at most
$`0.34`$ for a singleton and $`0.5605`$ for a pair, as verified in
`check_masks`. Together with covariance against the count of active
states this proves the claim for $`R_{kia}`$.

### The certificate for (19)

For each $`s,t`$, the table `CROSS` specifies $`K_{st},e`$ and
multipliers $`p_L,q_L`$ for functions $`L`$ among $`D_{kia},S_{kia},R_{kia}`$,
all in millionths. Each triple in the text field is the label and
the two multipliers. The check `check_cross` substitutes all possible
counts $`(h,j)`$ of the pairs and $`(z,w)`$ of the singletons. It verifies
```math
F\le K_{st}-e+\sum_L p_L L,\qquad
 G\le e+\sum_L q_L L
```
in 486 scalar tests. The multipliers and $`e`$ are nonnegative, with
$`p_L\ge q_L`$ on all $`R`$ terms. Thus the preceding inequalities apply
to the weighted sums, and $`e`$ contributes at most zero since the
restricted family is a subset of the full one. This proves the desired
bound with $`K_{st}`$. The same check verifies $`K_{st}+K_{ts}\le 2b`$,
completing (19).

## Restoring the root vertices

Fix proper nonempty $`T\subset E`$ and $`j\in T`$. In $`\mathcal U_T`$
distinguish $`P_j`$, possibly requiring a pair active in the other
retained list. Let $`n`$ be the number of incidences between endpoints
of $`P_j`$ and omitted lists. Write $`u,d`$ for the fractions $`U,D`$ in
this family. We prove the three inequalities
```math
u\le c+g d+\epsilon n,\qquad
 (g,c,\epsilon)\in
 \{(0.5,0.0166,0.010),(0.531,0.005,0.011),(2/3,-0.045,0.016)\}.
                                                               \tag{23}
```
Only the last is used when $`|T|=1`$, and in that case we assert
only the last. We may also use the estimates as count inequalities
for empty restricted families.

### An estimate for a retained pair

In any subcollection of $`P_j`$, let $`p,q`$ be the fractions of states
where a chosen retained pair is active and bad respectively. Write
$`h,l`$ for the numbers of omitted lists meeting its two endpoints,
ordered so $`h\ge l`$. We have
```math
q\le0.35p+\beta,\qquad
 \beta=0.068+(h+l)\begin{cases}0.032& h\le1,\\0.041&h=2.\end{cases}
                                                               \tag{24}
```
Also when $`h\le1`$,
```math
q\le 0.533p+0.032(h+l).                                     \tag{25}
```

To prove (24), condition on the pair active, assuming $`p>0`$. As in
(20) project away its endpoints labelled $`0,1`$ with $`h,l`$ omitted lists
respectively, and use events
$`D_v,B_v`$ as there. For $`B_v`$ require additionally that an active pair
in the other retained list still exists after deleting $`v`$, when
that extra restriction is imposed. The event $`D_v`$
is still contained in $`B_v`$, since no active edge witnessing the
extra restriction could contain $`v`$ in this event. Deleting $`v`$ from
a state of $`B_v`$ gives a state outside activation of our pair if the
opposite endpoint retains support. Otherwise delete both. This still
preserves the extra restriction, since that opposite endpoint occurs
in no other active edge. The two injections can coincide only on
$`D_0\cap D_1`$, so
```math
1/p\ge 1+\Pr(B_0)+\Pr(B_1)-\Pr(D_0\cap D_1),
 \qquad q/p=\Pr(D_0\cup D_1).
```

For each endpoint put $`m_v=4-h`$ or $`4-l`$ respectively. The alternatives
through it give $`m_v`$ disjoint pairs or singletons after projection.
For numbers $`a,b'>0`$ satisfying
```math
(3/4)^{100m_v}\le (a/0.71)^{71}(b'/0.29)^{29},
```
(1) gives nonpositive expectation for
```math
1_{D_v}-a-b'1_{B_v},
```
and also for its product with $`1_{D_{1-v}^c}`$. Indeed the families
used for (1) are union-closed, all list additions preserve the required
increasing events, and a singleton factor $`2^{-0.71}`$ is at most
$`3/4`$. The check `check_trades` uses the table `TRADES`. Each entry
lists the endpoint, the flag for multiplying by $`1_{D_{1-v}^c}`$,
and $`b',a`$ and a nonnegative multiplier in units of $`10^{-5}`$.
For each $`h,l`$ the weighted sum of the indicated functions dominates
```math
1_{D_0\cup D_1}-0.35-\beta(1+1_{B_0}+1_{B_1}-1_{D_0\cap D_1})
```
on the nine possibilities given by $`D_v\subseteq B_v`$ for each
endpoint. This proves (24). The conditional product comparison
also gives
$`q\le p[1-(1-(3/4)^{4-h})(1-(3/4)^{4-l})]`$.
Combining with (24) gives (25) by taking the smaller bound, checked
at their intersection when $`h=1`$.

### The certificate for (23)

Use the single-list functions with type $`0`$ only. In addition put
```math
T_i=R_{0i0}(0.35)-0.068i\binom{4-j}{i-j},
```
where $`j`$ here denotes the bad count. Its expectation is at most
$`0.032\binom3{i-1}n`$ if $`|T|=2`$, or $`0.041\binom3{i-1}n`$ otherwise.
Indeed sum (24) as for $`R_{kia}`$, using that each subcollection
allows at most the full number of states and each pair occurs in
$`\binom3{i-1}`$ subcollections. Likewise the expectation of
$`R_{040}(0.533)`$ is at most $`0.032n`$ for $`|T|=2`$ by (25).

For each line of (23), `RESTORE` and `check_restore` give nonnegative
multipliers in millionths for $`D_{0i1},S_{0i0}`$ with $`i=1,2,3`$,
then $`R_{040}(0.533)`$ and $`T_1,\ldots,T_4`$. On the fifteen possible
good and bad counts their weighted sum dominates $`U-gD-c`$.
The expectation bounds just given total at most $`\epsilon n`$
with these multipliers. The third row does not use $`R_{040}`$,
so this proves (23) in all required cases.

### Final count

Write $`E=\{i,j,l\}`$, $`T=\{j,l\}`$. Let $`W`$ count states of
$`\mathcal U_T`$ containing some pair of $`P_l`$. Apply (23) first to
$`P_j`$ with this restriction, then to $`P_l`$ without it and finally
to the single list from $`j`$ in $`\mathcal U_{\{j\}}`$. Since no bad
distinguished pair is equivalent to being able to remove the entire
list, this gives
```math
\begin{aligned}
 V_T&\ge (0.9834-0.010n_{ij})W-0.5V_l,\\
 W&\ge (0.995-0.011n_{il})N_T-0.531N_j,\\
 V_j&\ge (1.045-0.016(n_{ij}+n_{jl}))N_j-(2/3)N_\varnothing .
\end{aligned}
```
Here $`n_{ij},n_{il}\le8`$. Substitute the second inequality in the
first, discard the two nonnegative cross terms and average the two
orders of $`j,l`$. Sum over the three choices of $`i`$, adding the
single-vertex and empty counts. The remaining $`0.5\sum_j V_j`$
uses the last inequality. This cancels $`N_\varnothing`$, and the
constant coefficient of each $`N_j`$ is nonnegative because
$`0.9834\cdot0.531\le0.5\cdot1.045`$. For each ordered pair $`i,j`$
bound the error $`0.008n_{ij}N_j`$ by $`0.008n_{ij}N_{\{j,l\}}`$.
Consequently
```math
\sum_{T\subsetneq E} V_T\ge
 \sum_{i\in E}(0.9834\cdot0.995-0.019n)N_{E\setminus\{i\}},
 \qquad n=n_{ij}+n_{il}\quad(E\setminus\{i\}=\{j,l\}).
```
For each term $`n`$ is the sum of $`s+t`$ over the four pairs from $`i`$.
By (18) and the chord bound for the concave logarithm,
```math
N_{E\setminus\{i\}}/N_E\ge0.7643^{4-n/4}0.8403^{n/4}.
```
The product of this bound and the coefficient is greater than
$`5003/(3\cdot4997)`$ at both $`n=0,16`$, hence throughout by concavity
of its logarithm. Thus the number of states not containing $`E`$
exceeds $`(5003/4997)N_E`$, proving the claim.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

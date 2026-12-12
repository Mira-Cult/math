# Three or four points in a generator with local cycle conditions

[Back to the collection overview](../README.md)


In this case of Frankl's union-closed sets conjecture we use the
[incidence representation, projection at an edge, and disjoint-pair inequality](linear-triples.md),
including the exponent $`0.29`$ justified in the
[size-six argument](linear-triples.md#six-points-in-each-generator).
See also the [integer verification](../code/README.md#three-occurrences-at-small-sizes).

**Claim.** Suppose the generators have size $`k=3`$ or $`4`$, every
point lies in three generators, and the list is linear. Fix a point
with edge $`E`$ in the incidence hypergraph. No six-cycle of the
incidence graph may contain $`E`$ or an edge meeting $`E`$. Under ordinary counting
of all distinct unions, including the empty union, the frequency
of the point is greater than $`0.503`$ for $`k=3`$, and greater than
$`0.501`$ for $`k=4`$. In particular these are bounds at every point
for incidence girth at least eight.

## Three statuses

Put $`m=k-1`$. Project away the vertices of $`E`$, obtaining for each
$`i\in E`$ a list $`P_i`$ of $`m`$ pairs from the other edges through $`i`$.
Let $`\mathcal U_E`$ consist of all unions formed by these pairs and
the intact edges. Its size $`N_E`$ counts the admissible states
containing $`E`$ in the incidence representation. These correspond to
unions missing the specified point.

For a state formed by unions of edges, call a list **active** if at
least one edge on it is contained in the state. Call it **removable**
if the state can be formed without that list. An inactive list is
removable. Give the list status
```math
0=\text{inactive},\qquad 1=\text{active and removable},\qquad
 2=\text{not removable}.
```
Use the following tests on a status, also writing the same letters
for their indicators.
```math
D=\{0\},\quad O=\{1\},\quad A=\{1,2\},\quad W=\{0,1\}.
```
For disjoint lists, meaning that their vertex sets are disjoint,
individual removability is equivalent to simultaneous removability
of the specified lists. Indeed a vertex can lose its coverage
from at most one list. In particular the status of a list of
pairwise disjoint edges is the maximum of their individual statuses.

The three $`P_i`$ are mutually disjoint, by the exclusion of six-cycles
through $`E`$. At a state of $`\mathcal U_E`$ with statuses $`x_1,x_2,x_3`$
of these lists, the number of lifts meeting $`E`$ in a proper subset is
```math
R(x)=2^{\#\{j:x_j=1\}}-1_{\min x_j>0}.                        \tag{1}
```
Indeed including $`i`$ requires activity of $`P_i`$ and excluding it
requires removability of $`P_i`$. These are sufficient by simultaneous
removability, and the all-included possibility must be subtracted
when counted. Thus the desired ratio of unions containing the point
to unions missing it is the mean of $`R`$ over $`\mathcal U_E`$.

## Local count inequalities

For a triple of coefficients $`v`$, a bound for a status $`x`$ will mean
that the sum of $`v_x`$ over the specified states is nonpositive.
There is no independence assertion. We derive bounds from the bottom up.
In each step we use bounds on one status with tests on the others,
then average over the orders of the statuses.

At the root fix $`i\in E`$. On each other root list impose one of
the following requirements.

* For $`m=3`$ apply a test $`O,W,A`$ to the list status.
* For $`m=2`$ apply one of $`O,W,A`$ or the unrestricted test
  $`N=\{0,1,2\}`$ to each of the two individual pair statuses.
  Optionally also require that the list be active.

A $`W`$ test can be imposed by removing the tested list or pair
before forming unions. An $`O`$ test likewise removes it, and also
requires its activity in the resulting state. An $`A`$ test just
requires activity. These transformations are exact because the
pairs are mutually disjoint. They do not change the statuses
of pairs in $`P_i`$ for states satisfying the tests.

Next fix $`f=\{v,v'\}`$ in $`P_i`$. Impose any of $`D,O,A`$ on each
other pair of $`P_i`$, with $`D`$ simply requiring inactivity and
$`O,A`$ as above. Again this leaves the status
of $`f`$ unchanged. In the resulting family force $`f`$ active and
project away $`v,v'`$. The projected states are the unions of the
remaining projected edges, with all the activity and inactivity
requirements just imposed. Indeed $`f`$ covers $`v,v'`$, and these two
vertices lie in none of the lists used for those requirements.

The other original edges through $`v`$ yield a list $`L_v`$ of $`m`$
pairs, and likewise at $`v'`$. These lists are intact before the
projection at $`f`$, since an extra meeting with $`E`$ would violate
linearity or give a six-cycle through $`E`$. The pairs on each list
are disjoint by linearity. The two lists have disjoint vertex sets
since a common vertex gives a six-cycle through the original edge
of $`f`$. No vertex on either list can belong to any other pair
of $`P_i`$, again by exclusion of such a six-cycle. The lists
may meet other root lists. The activity requirements on those
other lists are increasing, and no inactivity requirements
were imposed on them.

Write $`y,z`$ for the statuses of $`L_v,L_{v'}`$ in this projected
system, taking removability relative to the edges remaining after
the previous list removals. Each projected state represents one
state with $`f`$ active. Its status there is 1 if $`A(y)A(z)=1`$ and
2 otherwise. The number of states it represents with $`f`$ inactive is
```math
I(y,z)=W(y)W(z)+W(y)A(z)+A(y)W(z).
```
Indeed one may omit both vertices, or keep just one. An omitted
vertex requires removability of its list, and a vertex kept alone
requires activity of its list. The earlier requirements do not
change, since they use neither vertex. All inactive states arise
this way since adding $`f`$ preserves the requirements. Consequently
the sum for a proposed bound $`v^*`$ on the status of $`f`$ is the
sum, over projected states, of
```math
I(y,z)v^*_0 + A(y)A(z)v^*_1 + (1-A(y)A(z))v^*_2.              \tag{2}
```

Finally, on the projected system impose any test $`D,O,A`$ on one
of $`L_v,L_{v'}`$, say $`L_{v'}`$. We obtain basic bounds on $`L_v`$.
Remove $`L_{v'}`$ for an $`O`$ test as before. All the lists required
inactive are disjoint from $`L_v`$ by the cycle conditions just
checked. Thus we can fix the bits on their vertices, retaining
only assignments meeting the inactivity requirements. All activity
requirements are increasing. For each fixed assignment, both the
family of unions now allowed and its subfamily surviving removal
of $`L_v`$ are union-closed. Every state of the subfamily augmented
by any collection of pairs from $`L_v`$ is in the larger family,
since the fixed bits are disjoint from those pairs and the other
requirements are increasing. The states of the larger family where
$`L_v`$ is inactive all belong to the subfamily.

Writing $`U,B,N`$ for the counts of inactive states, surviving states
and all states respectively on the slice, the disjoint-pair
inequality (1) at $`\lambda=0.29`$ gives
```math
U\le(3/4)^m B^{0.29} N^{0.71}\le cN+gB
```
whenever $`c,g>0`$ satisfy
$`(c/0.71)^{71}(g/0.29)^{29}\ge(3/4)^{100m}`$.
An empty subfamily causes no difficulty since then $`U=0`$.
Summing over slices gives the basic bound
$`(1-c-g,-c-g,-c)`$ on $`L_v`$ with all preceding tests in force.

## Exact verification

The tables in [check-linear-eight.py](../code/check-linear-eight.py) use millionths for every
coefficient, bound and multiplier. Their successive parts specify
the basic bounds, bounds on a single pair, bounds on a root list
(for $`m=3`$ only), and a lower bound $`b`$ on the mean of (1).

For clarity, let $`x`$ be a tuple of $`s`$ statuses at one step. For
each bound $`a`$ from the preceding step and each string of permitted
tests $`F_2,\ldots,F_s`$ the function
```math
\frac1{s!}\sum_{\pi\in S_s}
    a_{x_{\pi(1)}}\prod_{j=2}^s F_j(x_{\pi(j)})
```
has nonpositive sum, using that bound separately for every order
and with the tests imposed as above. Each certificate row gives a
proposed conclusion and a list of triples consisting of the test
string, the zero-based index of $`a`$ and a nonnegative multiplier.
The checker verifies that the resulting linear combination of
these functions dominates the following expression pointwise.

* At $`s=2`$ for the lists through the endpoints of a pair, it
  dominates (2) with the proposed pair bound.
* For $`m=3`$ at $`s=3`$ for the pairs of a root list, it dominates
  $`v^*_{\max x_j}`$ for the proposed root-list bound.
* For $`m=3`$ at $`s=3`$ for the root lists, it dominates $`b-R(x)`$.

For $`m=2`$ we use the single-pair bounds directly at the root.
Keep all six pair statuses grouped in three lists of two. For an
ordering of these lists and of each list write $`(p,q,r)`$ for the
three ordered tuples of two statuses each. Each term is
```math
a_{p_1}F(p_2) G(q_1,q_2) H(r_1,r_2)
```
averaged over all $`3!2^3=48`$ orderings. Here $`a`$ is a single-pair
bound, $`F`$ is a test $`D,O,A`$, and $`G,H`$ each specify two individual
tests from $`N,W,O,A`$ followed by an optional plus sign requiring
activity of that list. The resulting combination dominates
$`b-R(\max p,\max q,\max r)`$.

The averages are symmetric under the orderings in use, so sorted
tuples suffice, with both levels sorted in the six-pair check.
The checker verifies the basic bounds by integer powers, then
makes 134 and 172 scalar comparisons respectively. It gives
$`b=1.012675`$ for $`m=2`$ and $`b=1.005642`$ for $`m=3`$. Thus
$`b/(1+b)`$ gives the claimed frequency bounds.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

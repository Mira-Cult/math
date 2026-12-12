# At most four occurrences with bounded intersections

[Back to the collection overview](../README.md)


This gives Frankl's union-closed sets conjecture for a class of generators
of arbitrary sizes. In particular it applies when two generators meet
in at most one point and each point is in at most four generators.

**Theorem.** Let $`A_1,\ldots,A_n`$ be nonempty finite sets with $`n\ge1`$.
Identify points with identical incidence lists before checking the hypotheses.
Write $`d_i=|A_i|`$ after this identification. Suppose
```math
\begin{aligned}
 |A_i\cap A_j|&\lt d_i/2 &&(i\ne j),\\
 |\{i:p\in A_i\}|&\le4 &&(\text{every point }p).
 \end{aligned}
```
In the family $`\mathcal F`$ of distinct unions of the $`A_i`$, including the
empty union, every increasing probability law gives some point probability
at least one half.

Use the [incidence hypergraph](three-generators.md#counting-on-the-generator-set)
with one vertex per generator, and for each point the edge consisting
of all generators containing it. Identifying duplicate columns
preserves the inclusion order on rows and all point frequencies.
A generator of size one or two suffices by the
[upward injections](three-generators.md#a-proof-for-arbitrary-generator-sizes-and-intersections),
so assume each vertex $`v`$ has degree $`d_v\ge3`$.
This also justifies the application to pairwise intersections of size at most
one, even when smaller generators would violate the strict inequality.

## Transferring a forbidden configuration

We may also assume
```math
\text{no edge contains three vertices of degree three}. \tag{1}
```
Indeed three such generators would be three distinct triples through a
point, which [V04](../references.md), Theorem 2.21, excludes from an ordinary
counterexample. We justify its use for increasing weights.

In fact an increasing weighted counterexample containing the empty
row embeds on a single block into an ordinary counterexample, with
every old row still available and all additional coordinates zero
on those rows. First arrange a positive rational increasing probability
$`\nu`$ preserving the strict inequalities. One can mix with a little
uniform counting, round up on a sufficiently fine common grid, and
renormalize. On $`s`$ disjoint copies of the ground, take the upper closure
in $`\mathcal F^s`$ of all words of type $`s\nu`$, for $`s`$ divisible by
the common denominator. The family is union-closed. By the
[type calculation](lattice-sources.md#lifting-a-weighted-counterexample)
applied with complemented rows, each point in each block has uniform
frequency tending to its frequency under $`\nu`$. Indeed the upper closure
contains the whole type and every word in it has product probability at
least that of a word of the type. Thus exponential concentration of any
point's empirical frequency under $`\nu^{\otimes s}`$ survives uniform
counting on the upper closure, since the type has at least inverse
polynomial probability. Symmetry then gives the single-block conclusion.

Now adjoin every old row in the first block with the other blocks empty.
Any union with an old word of the upper closure stays in the upper
closure. The number of added rows is at most $`|\mathcal F|`$, while
the type alone grows without bound since $`\nu`$ has full support.
The ordinary frequencies therefore remain below half for large $`s`$.
This proves the transfer and hence (1), using [V04] as a published
input.

## Capacities

Work with $`S`$ uniform on a nonempty downset $`\mathcal D`$ of admissible vertex
sets, meaning unions of edges. An edge in $`S`$ is active. For $`v\in S`$ write
$`m_v=m_v(S)`$ for its number of active edges. Put
```math
w_v=\min\left(1,\frac{3d_v}{4(d_v-2)}\right),\qquad
 B(S,v)=2w_v(1-m_v/d_v).
```
We claim
```math
\sum_v\frac{w_v}{d_v}\sum_{E\ni v}\Pr(E\subseteq S)
       \le \frac12\sum_v w_v. \tag{2}
```
As in the three-generator argument the same inequality holds for any antitone law
on the admissible sets by decomposing into positive multiples of downset
indicators. It gives the theorem since active edges represent absent points.

Call $`v\in S`$ blocked if $`S-v=S\setminus\{v\}`$ is inadmissible. For any unblocked
$`v`$ its deletion stays in the downset. Pairing that state with $`S`$ and accounting
for all missing-vertex states shows that to prove (2) it suffices to pay $`w_v`$
for every blocked $`(S,v)`$ from two types of capacity summed over all states.

1. $`B(S,v)`$ at $`(S,v)`$ for $`v\in S`$.
2. $`w_v`$ at $`(T,v)`$ for $`v\notin T`$ and $`T+v\notin\mathcal D`$, whether $`T+v`$ is
inadmissible or is admissible and lies outside the downset.

Indeed twice the left side of (2) less $`\sum w_v`$, multiplied by $`|\mathcal D|`$,
is exactly the total to be paid less both total capacities.

A vertex $`a`$ in $`S`$ is a leaf if $`m_a=1`$. Use the preorder
```math
a\preceq v\quad\Longleftrightarrow\quad
 \text{every active edge through }a\text{ contains }v,
 \qquad
 D_S(v)=\{a\in S:a\preceq v\}.
```
The union of active edges avoiding $`v`$ is $`S\setminus D_S(v)`$. Thus $`v`$ is
blocked iff $`|D_S(v)|>1`$. A minimal class $`C`$ can always be deleted, since each
remaining vertex has an active edge avoiding $`C`$. Every active edge through any
member of $`C`$ contains $`C`$ and every vertex strictly above it. Write $`k(C)`$ for
the number of these edges. We have $`k(C)=1`$ precisely when $`C`$ consists of all
leaves on some active edge. For $`k(C)\ge2`$ the class and all vertices strictly
above it together have size at most three, since distinct edges have size at most
four.

For any blocked non-leaf $`v`$ with $`v\preceq u`$ for some $`u\ne v`$, the pair
intersection bound gives $`m_v<d_v/2`$, so $`B(S,v)`$ covers its whole cost. The
other blocked non-leaves form maximal singleton classes. Call these centres.
Write $`s_v`$ for the number of minimal classes strictly below a centre $`v`$.

## Charges from centres

We distribute the costs of centres to minimal classes below them. The charge on
each such class from $`v`$ will be at most
```math
3/4\quad(s_v=1),\qquad
 1/2\quad(s_v\ge2,\ d_v=3),\qquad
 3/8\quad(s_v\ge2,\ d_v\ge4).
 \tag{3}
```
There is one exception. Suppose $`s_v=1`$ with unique minimal class $`C`$ below $`v`$.
Every other vertex of $`D_S(v)`$ lies weakly above $`C`$, so every active edge
through $`C`$ contains $`D_S(v)`$. If $`D_S(v)`$ contains at least two vertices besides
$`v`$ and $`C`$, then $`C`$ is a single leaf and $`v`$ is its only centre. In that case
charge the full $`w_v\le1`$ to $`C`$.

Outside this exception we first pay $`w_v-3/4`$ whenever $`s_v=1`$, or when $`s_v=2`$
and $`d_v\ge4`$. Then split the remainder equally between the classes, giving (3).
If $`m_v<d_v`$ the initial payment fits in $`B(S,v)`$ because $`w_v(1-2/d_v)\le3/4`$.

When $`m_v=d_v`$ and an initial payment is required, move it to the capacity of $`v`$
in a smaller state $`T`$ as follows.

- If $`s_v=1`$, remove $`D_S(v)\setminus\{v\}`$. When this is just the minimal class
$`C`$, the vertex $`v`$ loses its $`k(C)`$ edges through $`C`$, strictly fewer than
$`d_v/2`$. Otherwise there is one other vertex $`z`$ removed, strictly above $`C`$. The
vertex $`v`$ loses its edges through $`z`$, including all through $`C`$, again fewer
than $`d_v/2`$. All remaining vertices except $`v`$ have an active edge avoiding $`v`$,
hence avoiding the removed vertices. Thus $`T`$ is admissible and $`v`$ is unblocked
there.
- If $`s_v=2`$ and some class $`C`$ strictly below $`v`$ is minimal with $`k(C)\ge2`$,
remove that class alone, choosing just one if needed. The vertex $`v`$ loses $`k(C)`$
edges, again fewer than $`d_v/2`$.
- Otherwise $`s_v=2`$ and both classes are leaf classes. Take the union of the
active edges other than the two leaf edges, leaving $`v`$ with $`d_v-2\ge2`$ active
edges.

In all cases $`T`$ is admissible and $`v`$ remains a maximal singleton class since it
retains at least half of its edges. Restoring all edges of $`v`$ recovers $`S`$, so
at most one initial payment is moved to $`(T,v)`$. It fits in $`B(T,v)`$. The cell
may also owe its own initial payment if $`v`$ is blocked at $`T`$. This requires a
transfer from a state with $`s_v=2`$, so that $`B(T,v)\ge4w_v/d_v`$ covers both
payments.

## Charges at missing vertices

To pay (3) we request amounts from some cells $`(T,a)`$ with $`T\in\mathcal D`$,
$`a\notin T`$ and $`T+a`$ inadmissible. We will also request modest reserves to help
with later transfers. Write
```math
d=d_a,\qquad w=w_a,\qquad \rho=w/d,\qquad
 \gamma=1/24,\qquad
 \lambda_d=\begin{cases}
 1/3&d=3,\\
 3/4-2w(1-1/d)/3&d\ge4 .
 \end{cases}
```
Thus $`1/6\le\lambda_d\le1/4`$ for $`d\ge4`$. Use the following constants.
```math
\begin{array}{c|rrrrrrrr|c}
 d&3&4&5&6&7&8&9&10&\ge11\\\hline
 \xi_d&1/6&1/12&31/240&1/16&13/168&1/24&15/224&3/64&0
\end{array}
```

All requests start at minimal classes $`C`$ at a state $`S`$, from members $`a\in C`$.
Write $`k=k(C)`$. They can have the following two forms.

* For $`|C|\ge2`$ use the cell $`(S\setminus C,a)`$.
* For a vertex $`v`$ strictly above $`C`$ with $`C`$ the unique minimal class below
$`v`$, use $`(S\setminus D_S(v),a)`$. We use this also for some $`v`$ which are not
centres.

Every active edge $`E`$ through $`a`$ contains the whole deleted set. In the second
form every member of $`D_S(v)`$ lies weakly above $`C`$. Both cells have the required
property since all active edges through $`a`$ need another removed vertex. At fixed
$`(T,a)`$ the requests use disjoint sets of incident edges. Indeed from $`E`$ one
recovers $`S=T\cup E`$ and then the deleted set, which identifies the form and the
vertex $`v`$ in the second form by its singleton maximum class whenever used below.
In particular their values of $`k`$ sum to at most $`d`$.

The following list specifies all requests. An amount toward a centre reduces the
charge still owed by $`C`$ to that centre. Any excess may be used at the same class
as indicated below.

* If $`k=1`$, request $`\xi_d`$ in the first form whenever available and in the
second form for each eligible centre. When $`C=\{a\}`$ and $`D_S(v)=\{a,v\}`$ for an
eligible centre $`v`$, replace that second request by $`\lambda_d`$. Such a request
will be called a **target of size one**, with size referring to $`k`$.
* Suppose $`k\ge2`$. For $`C=\{a\}`$ with two centres above it, request
```math
h_k=\left[3/4+\gamma 1_{k=2}-w(1-k/d)\right]_+
```
in the second form for each of these centres for which $`C`$ is the unique minimal
class below it. Here $`D_S(v)=\{a,v\}`$. When $`d\ge39`$ and $`k=2`$ this request
equals $`\gamma`$ and is a **target of size two**.
* For $`k\ge2`$, $`|C|=2`$ with one centre above it, request
```math
g_k=\left[3/8+2\gamma 1_{k=2}-w(1-2k/d)\right]_+
```
in the first form for each $`a\in C`$.
* The following reserves for $`k\ge2`$ are disjoint from the preceding requests.
When $`C=\{a\}`$ and $`v`$ is its only strict upper vertex, use the second form if
$`D_S(v)=\{a,v\}`$, $`d\ge11`$ and $`k\ge5`$. When $`C=\{a\}`$ has just two strict upper
vertices $`v,z`$ with $`v`$ strictly below $`z`$, use the second form for $`v`$ if
$`D_S(v)=\{a,v\}`$ and $`d\ge11`$. In these cases request $`k\rho`$. Finally for
$`C=\{a,v\}`$ with no strict upper vertex, request $`k\rho`$ in the first form if
$`d\ge11`$ and $`k\ge5`$, or $`k\xi_d`$ if $`d\le10`$.

Ignore zero amounts. At $`d\le10`$ all requests other than targets of size one have
amount at most $`k\xi_d`$, by substitution for $`k<d/2`$. At $`d\ge11`$ all requests
other than targets have amount at most $`k\rho`$. Indeed for $`k\ge3`$ this follows
for $`h_k,g_k`$ from $`w\ge3/4`$ and $`k<d/2`$, while $`h_2=\gamma`$ and $`g_2=0`$ at these
degrees. We have $`\gamma\le2\rho`$ through $`d=38`$. Moreover at $`d\ge11`$ **every**
request deletes a pair $`\{a,v\}`$ with $`D_S(v)=\{a,v\}`$, and all have $`k\ge2`$
apart from targets of size one. For $`k=2,3,4`$ at such a degree the active edges
through $`a`$ in the request have a common vertex besides $`a,v`$.

### Paying the original costs

For every member $`a`$ of a minimal class with $`|C|\ge2`$, first pay its own cost
$`w`$ from $`B(S,a)`$. This leaves $`w(1-2k/d)`$. For a singleton the full $`2w(1-k/d)`$
is available. We check that, if the requests are met, the charges of (3) are
covered. For now we need none of the reserves in the last bullet.

* For $`|C|\ge2`$, $`k=1`$, put $`r_a=w(1-2/d)`$. Direct substitution gives
$`r_a+\xi_d\ge1/2`$ and $`r_a+3\xi_d\ge3/4`$. After the first requests the class has
$`\sum_{a\in C}(r_a+\xi_{d_a})`$. This covers up to two centres each costing at
most $`\max(1/2,3/4-\sum_{a\in C}\xi_{d_a})`$ after the second requests.
* If $`|C|\ge2`$, $`k\ge2`$ and there is a centre above $`C`$, then $`|C|=2`$ and there
is just one centre. The requests $`g_k`$ and remaining capacities give $`3/8`$ per
member for that centre and leave at least $`2\gamma`$ extra per member when $`k=2`$.
* If $`C=\{a\}`$, $`k\ge2`$ and there is just one centre above it, the available
capacity is at least $`w\ge3/4`$. If there are two centres, both have degree at
least five. Each half of the capacity already covers $`3/8`$. For each centre with
$`s_v=1`$ that half together with $`h_k`$ covers $`3/4`$. In fact at $`k=2`$ this leaves
at least $`2\gamma`$ extra altogether, since each half is then at least
$`3/8+\gamma`$ even without requests.
* For a singleton leaf $`a`$, $`B(S,a)\ge4/3`$, rising to $`3/2`$ for $`d\ge4`$. One
centre always fits, even in the exception to (3). Two cost at most $`3/4`$ each and
for $`d=3`$ each costs at most $`\max(1/2,3/4-1/6)`$ after requests. If there are
three centres then each with $`s_v=1`$ has $`D_S(v)=\{a,v\}`$. At $`d\ge4`$ each thus
costs at most $`B(S,a)/3`$ after requests. At $`d=3`$ each costs at most $`5/12`$
except possibly degree-three centres costing $`1/2`$. There is at most one of those
by (1), and $`1/2+2(5/12)=4/3`$.

## Transfers between requests

At a fixed missing cell $`(T,a)`$ pay all requests up to its capacity $`w`$,
supplementing the cell by transfers. Each transfer has an ordered pair of
distinct requests, with the second one a target. We count its amount toward that
target. All requests used in transfers have states of the form
```math
S=T+a+v,\quad D_S(v)=\{a,v\},\qquad
 S'=T+a+u,\quad D_{S'}(u)=\{a,u\}.                              \tag{4}
```
In the second state $`u`$ is a centre and $`a`$ unblocked. In the first, $`a`$ is
either unblocked or in the minimal class $`\{a,v\}`$. In particular different
requests used here have different vertices $`v`$. Denote the transfer amount by
$`\beta_{vu}`$.

For $`d\le10`$ pay all nontargets first, leaving at least $`w-(d-n)\xi_d`$ for the
$`n`$ targets. If $`n\le1`$ this suffices. For $`n\ge2`$ use all ordered pairs of
targets with amount
```math
\frac{[n\lambda_d-w+(d-n)\xi_d]_+}{n(n-1)} .
```
This gives at most $`\lambda_d`$ to each target and fits the remaining capacity.
The maxima over $`2\le n\le d`$ at $`d=3,\dots,10`$ respectively are
```math
0,\quad 0,\quad 1/240,\quad 1/180,\quad 1/168,\quad
 1/168,\quad 23/2240,\quad 1/80 .
```

For $`d\ge11`$ let the nontargets have amounts $`z_v`$ of total $`H\le w`$, and the
targets amounts $`\ell_u\in\{\lambda_d,\gamma\}`$ of total $`A`$. When $`A=0`$ no
transfers are needed. For $`A>0`$ transfer
```math
\frac{\ell_u}{A}\frac{z_v}{H}\big([H+A-w]_+-[A-w]_+\big)
```
from each nontarget to each target, omitting this step when $`H=0`$. Between
distinct targets use
```math
\frac{\ell_u}{A}\frac{\ell_v}{A-\ell_u}[A-w]_+ .
```
The total paid to each target by transfers is its share $`\ell_u/A`$ of the excess
$`[H+A-w]_+`$, as required. A nontarget of size $`k`$ gives at most
$`\ell_u z_v/w\le\ell_u k/d`$ to any target, since $`H\le w`$. Between targets the
amount is at most
```math
\ell_u\ell_v\,\frac{A-3/4}{A(A-1/4)}\le \frac5{12}\ell_u\ell_v
```
when $`A>w`$, the last inequality following by clearing denominators. Thus between
targets at every degree the amount is at most $`5/192`$, and when the receiving
target has size two it is at most $`5\gamma/48`$. Every transfer has amount at most
$`1/8`$ and every target receives total amount at most $`1/4`$ from transfers. Here
we used that degree three makes no transfers.

### Where the amounts are charged

Put $`W=S+u=S'+v`$. This is admissible. The $`k`$ active edges through $`a`$ at $`S`$ are
exactly the ones through $`a`$ at $`W`$ avoiding $`u`$, and all contain $`v`$. The
corresponding $`l`$ edges at $`S'`$ are exactly those avoiding $`v`$, and all contain
$`u`$, where $`l=1,2`$ is the target size. Every further active edge through $`a`$ at
$`W`$ contains both $`u,v`$.

If $`W\in\mathcal D`$, charge the amount directly to $`(W,a)`$. Here $`u`$ is
unblocked. If $`a`$ is blocked at $`W`$, then $`D_W(a)=\{a,v\}`$ since $`S'-a`$ is
admissible. In that case the source at $`S`$ had to be the pair class $`\{a,v\}`$,
since otherwise $`S-a`$ and $`S'-a`$ are both admissible. In particular $`k\ge2`$ and
$`v`$ is unblocked in $`W`$.

Otherwise $`(S,u)`$ has capacity $`w_u`$ since $`W`$ is admissible but outside
$`\mathcal D`$. No request uses such a cell. Group the transfers with this $`(S,u)`$,
writing $`N`$ for the number of distinct labels $`a`$ involved and $`Q`$ for their
total amount. For each $`a`$ the total is at most $`1/4`$. Indeed for a leaf there
are at most three choices of $`v`$ and each transfer is between targets. Otherwise
there are at most two choices of $`v`$, and only one when $`a`$ is blocked at $`S`$.
Thus $`Q\le N/4`$.

When $`Q>w_u`$, put $`K=\max(N,6)`$. For each label $`b`$ of this group choose one of
its transfers, with source vertex $`v_b`$ and target vertex $`u`$. Denote its two
edge lists through $`b`$ by $`\mathcal E_b,\mathcal F_b`$ at $`S,S-v_b+u`$
respectively, of sizes $`k_b,l_b`$. For each transfer (4) spread $`1/K`$ of its
amount to $`(S',b)`$ for each $`b\ne a,v`$ subject to the following tests.

1. Every edge of $`\mathcal F_b`$ avoids $`v`$.
2. If $`l_b=1`$ and $`k_b\ge2`$, exclude the transfer when exactly one edge of
$`\mathcal E_b`$ avoids $`v`$ and that edge and the sole edge of $`\mathcal F_b`$ have
three common vertices.
3. If $`k_b=l_b=1`$ and the two edges have three common vertices, require that one
chosen active edge at $`S`$ through $`v_b`$ avoiding $`b`$ also avoids $`v`$. This chosen
edge exists since $`v_b`$ is a centre in this case.

For fixed $`b`$, the transfers with $`a=b`$ or $`v=b`$ have total amount at most $`1/4`$.
Indeed the latter case requires $`b`$ blocked, leaving at most one choice with
$`a=b`$ and one with $`v=b`$, since $`D_S(v)`$ determines $`a`$. We claim at most three
further choices of $`v`$ are excluded. For the first test there are at most two, or
three if $`l_b=2`$ since the two distinct edges then share $`b,u`$ and another
vertex. In the second test at most one extra $`v`$ is excluded. For $`k_b=2,3,4`$,
the edges of $`\mathcal E_b`$ have another common vertex besides $`b,v_b`$. None of
these three vertices can be $`v`$ since $`D_S(v)=\{a,v\}`$ and $`b\ne a,v`$. The sole
possible surviving edge is determined by the three common vertices with
$`\mathcal F_b`$ and $`v_b`$, since $`\mathcal F_b`$ avoids $`v_b`$ and contains
$`u\notin S`$. Hence any one other edge has at most one position for $`v`$. For
$`k_b\ge5`$, two choices each lying in at least $`k_b-1`$ edges would occur together
in at least two edges already containing $`b,v_b`$, impossible. In the third test
there are at most three choices in the chosen edge besides $`v_b`$, and none from
the first test, since every vertex of the sole $`\mathcal E_b`$ edge is weakly
above $`b`$.

Each $`v`$ in the group determines at most one transfer. The excluded amount for
$`b`$ is therefore at most $`1/4+3/8=5/8`$. After spreading, the total remaining at
$`(S,u)`$ is at most
```math
(1-N/K)Q+5N/(8K)\le3/4 .
```
For $`N\ge6`$ this is immediate. Otherwise use $`Q\le N/4`$ and $`N(17-2N)/48\le3/4`$
for integer $`N`$. Charge the remainder there. When $`Q\le w_u`$ simply use the cell
without spreading.

For fixed receiving state $`S'`$, label $`b`$, and added vertex $`u`$, the set
$`D_{S'}(u)`$ determines $`a`$, so also $`T`$ and the target request. The total spread
charge to this cell for this $`u`$ is therefore at most $`(1/4)/6=\gamma`$. $`u`$ is
blocked here, which precludes direct charges with the same added vertex.

## Receiving cells

Consider any cell $`(Y,b)`$ receiving direct or spread charges. Use $`d=d_b`$,
$`w=w_b`$, $`m=m_b(Y)`$, and call a vertex other than $`b`$ common if it belongs to
every one of the $`m`$ active edges through $`b`$. Each charge has an ordered pair
$`v,u`$ of distinct vertices other than $`b`$ with the following properties.

* Every one of the $`m`$ edges contains $`v`$ or $`u`$. At least one avoids $`u`$.
Exactly $`l=1,2`$ avoid $`v`$ and when $`l=2`$ these two edges share a vertex besides
$`b,u`$. If $`d\le38`$ then $`l=1`$.
* For a direct charge this is the pair in (4). At most one direct charge uses a
fixed ordered pair, since $`Y,b,u,v`$ recover the states. The number $`k`$ of edges
avoiding $`u`$ is its source size. For a spread charge use $`v_b,u`$ in the
construction. The edges avoiding $`v_b`$ are precisely $`\mathcal F_b`$ by the first
test. At least one edge from $`\mathcal E_b`$ remains active since $`b\ne a,v`$ in
(4) and $`D_S(v)=\{a,v\}`$ there. At $`d\le10`$ the number of edges avoiding $`u`$ for
either kind of charge is one.

In particular $`m\ge2`$, $`m-l<d/2`$ by the pair bound at $`b,v`$, and no more than two
vertices are common. Neither $`v`$ nor $`u`$ is common. For fixed $`u`$ there are
either direct charges or spread charges, and the latter total at most $`\gamma`$.
In counting ordered pairs we may thus use a bound for the direct amount increased
to $`\gamma`$ if smaller, or group by $`u`$ for sharper bounds. In a blocked cell
**all direct charges have the same $`v`$**, since then $`D_Y(b)=\{b,v\}`$.

We first give the bounds needed on the amounts arriving and then check their
payment. For a recurring count, call a vertex on at least one of the edges a
candidate if its number of missed edges $`l`$ is one or two, with only one allowed
at $`d\le38`$. For a given $`v`$ the vertex $`u`$ has at most three choices on a missed
edge, reduced to two when there is a common vertex. With $`l=2`$ it has at most two
choices, reduced to one with a common vertex, since the two missed edges are
distinct.

### No common vertex

Here the spare capacity after all initial payments is at least
```math
B(Y,b)-(w-3/4)\quad\text{if unblocked or }d=3,\qquad
 B(Y,b)-2(w-3/4)\quad\text{otherwise}.                         \tag{5}
```
Indeed $`b`$ has no strict upper vertex, so it owes no further payments to any
centre. A transfer of an initial payment into a blocked cell requires degree at
least four.

For $`d\le10`$ all direct charges are between targets and require $`b`$ unblocked.
Both vertices of each pair are candidates. At $`m=2`$ there are at most six
candidates, giving at most $`18\gamma=3/4`$ by ordered pairs, or $`6\gamma`$ for
blocked cells. The latter bound also applies at $`d=3`$, since there are no direct
charges there. These fit (5) by substitution. At $`m\ge3`$ we have $`d\ge2m-1`$ and
at most four candidates since each occupies $`m-1`$ of $`3m`$ positions. The bounds
are thus $`12\gamma=1/2`$ if unblocked and $`4\gamma=1/6`$ otherwise. These again fit
(5) for $`5\le d\le10`$ and $`m\le(d+1)/2`$.

For $`d\ge11`$ with only $`l=1`$ possible and $`m\le4`$, there are at most eighteen
ordered pairs if $`m=2`$ and at most twelve otherwise. At $`m=2`$ each costs at most
$`\gamma`$ by the bound between targets. For $`m=3,4`$ each costs at most $`3/44`$
since $`k\le3`$ and a nontarget gives at most $`k/(4d)`$. Thus the total is at most
$`12(3/44)`$ or $`18\gamma`$, both below $`5/6`$. The smaller bound in (5) is
$`3/2-3m/[2(d-2)]\ge5/6`$.

If $`d\ge39`$ and $`m\le7`$, each pair costs at most $`\gamma`$, since
$`k/(4d)\le6/(4\cdot39)`$. There are at most eighteen ordered pairs. To see this,
remove $`b`$ from the edges. A pair meeting all the resulting sets of size at most
three must take one member from a fixed set and the other from a set avoiding
that first member. Such a set exists by the no-common-vertex hypothesis. This
gives at most nine unordered pairs. Thus $`18\gamma`$ suffices, within (5).

For the remaining cases there are at most two candidates. Indeed three missing at
most one edge each when $`m\ge5`$, or at most two each when $`m\ge8`$, would occur
together in at least two distinct edges already containing $`b`$. With $`l=1`$ the
cost per pair is at most $`\max(\gamma,\lambda_d(m-1)/d)\le1/8`$. With $`l=2`$ it is
at most $`\gamma`$. If $`b`$ is blocked the charge is at most
```math
3/8+3\gamma=1/2,
```
using the unique direct $`v`$. This fits (5), since $`m\le(d+1)/2`$ for $`d\le38`$ and
$`m\le(d+3)/2`$ otherwise. For $`b`$ unblocked, if at least one candidate misses two
edges the same bound suffices by the per-pair bounds. When two candidates miss
one edge each, and different edges, each missed edge contains the other
candidate. That choice of $`u`$ has $`k=1`$ for direct charges, so the total is at
most $`4/8+2\gamma`$. Finally when they miss the same edge, or there is only one
candidate missing one edge, use
```math
6\max(\gamma,\lambda_d(m-1)/d)\le 3/4-w/d.
```
This follows from $`m\le(d+1)/2`$ and $`\lambda_d=1/4-1/[2(d-2)]`$. The unblocked
bounds all fit (5), using $`m\le(d+3)/2`$ only for $`d\ge39`$.

### One common vertex

Write $`z`$ for the common vertex. Here $`m<d/2`$. We claim that at most $`1/4`$
arrives in each case considered below, except for a case with small $`m`$ with much
larger spare capacity. When the cell is blocked with no direct charge we will
usually use the sharper bound $`1/6`$.

* For $`m=2`$ only transfers from targets of size one to targets of size one can
occur directly. There are at most four choices for $`u`$ with at most two opposite
choices per $`u`$. Hence the total is at most $`4\max(\gamma,2\cdot5/192)<1/4`$, or
$`4\gamma`$ if blocked, since direct charges would need $`k\ge2`$ then.
* For $`3\le m\le5`$ and $`d\ge39`$, use the same pair count as above after removing
both $`b,z`$. The remaining sets have size at most two and no common vertex, giving
at most eight ordered pairs, each costing at most $`\gamma`$. The spare is at least
$`B(Y,b)-w>1/3`$, since $`b`$ can owe at most its own $`w`$ if blocked or $`3/4`$ to $`z`$
if unblocked.
* At $`m=3`$, $`d\le38`$, there are at most three candidates, each on two edges.
Three candidates occupy all six slots besides $`b,z`$, and every direct charge then
has $`k=1`$. The bound is $`6\gamma`$ by pairs. Two candidates necessarily miss
different edges, since otherwise two edges coincide. There are at most four
ordered pairs and for direct charges the amount is at most
$`\max(5/192,2/(4\cdot11))`$ since nontarget sources require $`d\ge11`$. The same
bound applies with just one candidate. There are at most four choices of $`u`$ in
all cases, so without direct charges the total is at most $`4\gamma`$.
* Otherwise at most one candidate is possible. Two candidates each missing one
edge when $`m\ge4`$, or each missing at most two when $`m\ge6`$, would occur together
at least twice with $`b,z`$. The charge is at most $`2/8=1/4`$, or $`2\gamma`$ without
direct charges.

Suppose first $`b`$ is unblocked. It is a singleton minimal class with just one
strict upper vertex. The charge there fits after paying at most $`3/4`$ for $`z`$ if
$`m\le4`$ or $`d\le10`$, since then $`B(Y,b)\ge1`$. For the other cases, if $`z`$ has
several minimal classes below it, its cost at $`b`$ is at most $`3/8`$ since
$`d_z>2m`$. Otherwise $`D_Y(z)=\{b,z\}`$ and the reserve in the last bullet of the
request list supplies $`m\rho`$. This suffices because
```math
B(Y,b)+m\rho-3/4=w(2-m/d)-3/4\ge3/8.                        \tag{6}
```

Suppose $`b`$ is blocked. Its own cost $`w`$ is already covered since $`m<d/2`$. For
$`m=2`$ even $`B(Y,b)-w\ge1/5`$ suffices for the incoming $`4\gamma`$. If the class
$`\{b,z\}`$ is minimal it has no centre above it. For $`m\ge3`$ use the reserve of
$`m\rho`$ when $`d\ge11`$ and $`m\ge5`$, enough by $`B(Y,b)+m\rho-w=w(1-m/d)\ge3/8`$. At
$`d\ge11`$ and $`m\le4`$, $`B(Y,b)-w\ge1/4`$. At $`d\le10`$ direct charges at blocked
cells do not occur and $`B(Y,b)-w+m\xi_d\ge1/6`$ by substitution.

It remains to account for blocked, nonminimal $`b`$ at $`m\ge3`$. Apart from the
$`3\le m\le5`$, $`d\ge39`$ case already paid, we can use an extra amount of $`1/6`$ in
the absence of direct charges, or $`1/4`$ when there is a direct charge. We obtain
this from one minimal class $`C`$ strictly below $`b`$, selected arbitrarily. If
there is a direct charge, $`D_Y(b)=\{b,v\}`$ with $`v`$ unblocked and $`k(\{v\})\ge2`$,
so the class must be $`\{v\}`$. We check simultaneous availability at each possible
$`C`$.

1. If $`k(C)\ge2`$, the class is a singleton $`\{a\}`$ and the only two strict upper
vertices are $`b,z`$, with $`b\preceq z`$. If they are equivalent neither is a centre
and $`B(Y,a)\ge3/4`$ covers both extra amounts. Otherwise just $`b`$ needs this help
from $`C`$. If $`z`$ has several minimal classes below it, the charge to $`C`$ is at
most $`3/8`$. If it has only $`C`$, then $`D_Y(b)=\{a,b\}`$. When $`d_a\le10`$ use
$`B(Y,a)-3/4\ge1/4`$. Otherwise the reserve at $`Y\setminus D_Y(b)`$ gives (6) with
$`a,k(C)`$ in place of $`b,m`$. This leaves at least $`1/4`$ for $`b`$ in each case.
2. If $`k(C)=1`$ no extra amount requested here can involve a direct charge. For
$`|C|\ge2`$ there is at most one centre and at most two extra amounts. If there is
a centre costing $`3/4`$ only one extra amount is possible. The sum of
$`r_a+\xi_{d_a}`$ over members is at least one, enough.
3. For $`C=\{a\}`$ a singleton leaf, there are at most two extra amounts since a
maximal single vertex cannot need this help, and a class of three equivalent
vertices has at least two common vertices per member. With at most one centre,
use $`B(Y,a)\ge4/3`$, enough even for the exceptional cost one plus $`2/6`$. With two
centres, one is $`z`$ and the other, say $`v`$, is incomparable with $`b`$. Only $`b`$
can need help and $`D_Y(v)=\{a,v\}`$ if $`s_v=1`$. In that case the target of size
one contributes $`\lambda_{d_a}`$, so $`B(Y,a)+\lambda_{d_a}\ge3/2+1/6`$. If
$`s_v\ge2`$ its charge is at most $`1/2`$. This leaves enough at $`d_a\ge4`$. At
$`d_a=3`$ either the other centre also costs at most $`1/2`$, or its second-form
request supplies at least $`1/6`$.

### Two common vertices

This requires $`m=2`$. A direct charge uses size-one targets at both ends. For a
spread charge we must have $`l_b=1`$ and exactly one edge left from $`\mathcal E_b`$,
forcing $`k_b=1`$ by the second test. Thus there are two choices of added $`u`$ with
at most one opposite choice each. Together they cost at most $`2\gamma`$.

If $`b`$ is unblocked, the payment for singleton classes with $`k=2`$ and two centres
has already left $`2\gamma`$ for this. With at most one centre, $`B(Y,b)\ge6/5`$
leaves enough after at most $`3/4`$. To check simultaneous use in the
one-common-vertex case above, $`b`$ could also have given extra amounts to its two
strict upper vertices. With one centre at most one extra amount of $`1/4`$ is
possible, and $`6/5-3/4-1/4\ge2\gamma`$. With no centre even two such amounts fit.
If $`b`$ is blocked, there are only spread charges. In the notation for one such
charge, the two edges through $`b`$ have three common vertices and the remaining
vertices are $`v_b,u`$. Neither lies weakly below $`b`$. Indeed $`u`$ is a centre in
$`Y`$ and for $`v_b`$ this follows from the third spread test. Any vertex weakly
below $`b`$ lies on one of the two edges through $`b`$, so the only possibilities
besides $`b`$ are equivalent to $`b`$. Hence $`b`$ lies in a minimal class of size at
least two. With one strict upper vertex the payment for $`g_2`$ already left
$`2\gamma`$ for each member. With no strict upper vertex, $`B(Y,b)-w\ge1/5`$
suffices.

This accounts for every direct and spread charge. All the reserve requests were
included before the transfers were assigned, and the checks at minimal classes
cover simultaneously every use made of their capacities. Thus no further requests
are needed. This proves (2) and the theorem.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

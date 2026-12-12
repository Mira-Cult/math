# Exact capacity ratios and disjunctive powers for cycles

For every $`m\ge4`$, with $`a=\lfloor m/2\rfloor`$, we prove
```math
 \begin{aligned}
 \sup_K \frac{\Theta(C_m\boxtimes K)}{\Theta(K)}
    &=m/2,&
 \sup_K \frac{\Theta(\overline C_m\boxtimes K)}{\Theta(K)}
    &=m/a,\\
 \lim_{n\to\infty}\Theta((\overline C_m)^{\vee n})^{1/n}
    &=2,&
 \lim_{n\to\infty}\Theta(C_m^{\vee n})^{1/n}
    &=a .
 \end{aligned}
\tag{1}
```
Here $`K`$ ranges over nonempty finite graphs, $`\boxtimes`$
denotes strong product and $`\vee`$ the disjunctive product,
where adjacency in any factor gives adjacency. In particular
a disjunctive power is a *different channel* on the same words
as a strong power. Both instances of $`\Theta`$ still use strong
powers in the definition of Shannon capacity.

The first supremum for $`C_7`$ is $`7/2`$. In fact a specific
additional factor $`K=(\overline C_7)^{\vee256}`$ gives a ratio
strictly greater than the Lovász number of $`C_7`$. No claim
that the supremum is attained is needed. These results give no
new estimate on the capacity of the seven-cycle by itself.

The proof works for all [fraction graphs](../references.md#ordered-matrices)
and their complements. A single minimal spectral point attains
the fractional clique cover value on all these graphs. On the
cycles and their complements the conclusion holds for all vertex
weights, with uniform $`O(\sqrt n)`$ factors in the disjunctive
power bounds. The construction uses matrices that vanish in
just one order on each edge. Slicing a tensor power according
to the sum of the letter indices recovers both orders of every
required zero.

For comparison, [Bukh and Cox](../references.md#ordered-matrices)
already prove the fractional Haemers value $`m/2`$ on odd cycles
of length $`m\ge5`$.
A single spectral point with a high value on a cycle would not
by itself give a lower bound for a capacity ratio. The use of
a **minimal** point and the estimates on disjunctive powers
supply the additional information here.

## Notation

Use the [minimal spectrum and simultaneous selection theorem](minimal-spectrum.md#spectral-norms-and-vertex-weights).
In particular, $`G^n=G^{\boxtimes n}`$, and
$`(\overline G)^{\vee n}=\overline{G^n}`$.
Two distinct nonadjacent vertices are **separated**.
A spectral point $`f`$ takes nonnegative values, is one at
a single vertex, is additive on disjoint unions, multiplicative
on strong products and monotone under maps preserving separation.
It is minimal if no distinct spectral point lies pointwise below
it. Minimal points have absolute monotone norms $`f(G,w)`$ on
vertex weights, multiplicative on product weights. Write
$`\alpha_w(G)`$ for the largest weight of an independent set and
$`\Theta_w(G)=\lim_n\alpha_{w^{\otimes n}}(G^n)^{1/n}`$.
Weights are nonnegative.

For any minimal point,
```math
 \Theta_w(G)\le f(G,w)\le
 \kappa(G,w):=\max_{z\in\mathcal Q(G)} w\cdot z,\qquad
 \mathcal Q(G)=\{z\ge0:z(C)\le1\ \text{on every clique }C\}.
```
Indeed each clique indicator has norm one. Combine these
indicators using any fractional clique cover of $`w`$ and
apply linear programming duality. We write $`z(C)=\sum_{i\in C}z_i`$.

A matrix over a field $`\mathbb F`$ **fits** a graph if its
diagonal entries are one and it vanishes at separated pairs.
Let $`h_\mathbb F(G)`$ be the minimum rank of such a matrix.
It bounds independence since the principal submatrix on a
code is an identity, and is submultiplicative under strong
products by tensoring. Consequently there exists a single
minimal point $`f`$ satisfying
```math
                    f(X)\le h_\mathbb F(X)
                    \qquad\text{for every }X.                   \tag{2}
```
Indeed use simultaneous selection for all nonempty $`X`$ with
uniform weight $`1/h_\mathbb F(X)`$. We may extend the field
to an infinite one first and use a point satisfying (2) over
that extension. This works also for the original field since
fitting rank cannot increase on extending scalars.

## An ordered matrix inequality

Replace vertex $`i`$ by $`d_i\ge0`$ copies, assigning each
copy $`x`$ a level $`l(x)`$ in $`\{0,\ldots,L\}`$.
Write $`x\sim y`$ if the original vertices are equal or
adjacent. Suppose a matrix $`A`$ on the copies has rank
at most $`r>0`$, diagonal one, and
```math
          A_{xy}=0\quad\text{if }x\ne y,\quad x\sim y,
                                   \quad l(x)\le l(y).           \tag{3}
```
Ties require both zeros. Set $`z_i=d_i/r`$, using integer
$`d_i,r`$. Since the matrix on the copies of a clique
is triangular with unit diagonal, $`z\in\mathcal Q(G)`$.

**Theorem.** Write $`Z_n=\overline{G^n}`$. Every minimal point
satisfying (2) obeys
```math
 \begin{aligned}
 f(Z_n,z^{\otimes n})
       &\le B_n(L):=\min\{1+nL,\ 2+6L\sqrt n\},\\
 f(G,w)&\ge w\cdot z .
 \end{aligned}
\tag{4}
```
We may use the closure of all $`z`$ from (3) with fixed
$`L`$. This closure is convex.

To see the first bound, form $`A^{\otimes n}`$ and zero out
entries between words with different sums of levels. Each of
the at most $`1+nL`$ remaining principal blocks has rank at
most $`r^n`$. This matrix fits the independent blowup of $`Z_n`$
with multiplicity $`d_{i_1}\cdots d_{i_n}`$ on each word
$`(i_1,\ldots,i_n)`$. Indeed two separated vertices of the
blowup are distinct words of copies with $`x_j\sim y_j`$
in every coordinate. If their level sums agree then some
differing coordinate has $`l(x_j)\le l(y_j)`$, so the
corresponding entry is already zero. Now apply (2) and
the independent blowup definition of weighted $`f`$.

For the sharper estimate choose independent uniform signs
$`\sigma_j`$ and slice by $`\sum_j \sigma_j l(x_j)`$, using
$`A^\top`$ in every coordinate with negative sign. The same
zero argument works. Retain only sums of magnitude at most
$`L\sqrt{2n}`$. At most $`1+3L\sqrt n`$ blocks remain.
For each word of copies this random sum has mean zero and
variance at most $`nL^2`$, so the retention probability is at
least $`1/2`$ by Chebyshev's inequality, also trivially for
$`L=0`$. The retained multiplicities give a weight vector with
norm at most $`(1+3L\sqrt n)r^n`$ by (2). Average the vectors
and use convexity and monotonicity to prove the first line of
(4).

The diagonal is independent in $`G^n\boxtimes Z_n`$.
With the indicated product weights this gives
```math
       (w\cdot z)^n\le f(G,w)^n f(Z_n,z^{\otimes n}).
```
Taking roots proves the second line. Both inequalities extend
by continuity. Block sums of matrices with the same bound $`L`$
on levels give convex combinations with coefficients proportional
to their rank budgets $`r`$, and repeating summands realizes
all rational proportions.

### Uniform consequences

Suppose every nonzero extreme point of $`\mathcal Q(G)`$
arises from (3) for some $`L`$ over one fixed field.
Since there are finitely many, we can take a common $`L`$.
The zero vector poses no condition. Then for every minimal
point as in (2),
```math
 \begin{aligned}
 f(G,w)&=\kappa(G,w),\\
 \alpha_w(\overline G)^n
    &\le\Theta_{w^{\otimes n}}(Z_n)
       \le f(Z_n,w^{\otimes n})
       \le B_n(L)\alpha_w(\overline G)^n.
 \end{aligned}
\tag{5}
```
For the last inequality use $`z=w/\alpha_w(\overline G)\in
\mathcal Q(G)`$ when $`w\ne0`$. The first inequality follows
by taking the product of a maximum weight clique in $`G`$.

A corresponding estimate holds for empirical types. Take a
distribution $`p`$ with $`np`$ integral, and let $`T_p`$ be
the set of words with those counts. Put
```math
       J(p)=-\max_{z\in\mathcal Q(G)}\sum_i p_i\log z_i,
```
omitting terms with $`p_i=0`$. Then
```math
 \frac{\exp(nJ(p))}{(n+1)^{|V(G)|}}
 \le\alpha(Z_n[T_p])\le\Theta(Z_n[T_p])
 \le f(Z_n[T_p])\le B_n(L)\exp(nJ(p)).                         \tag{6}
```
Indeed at a maximizer $`z`$, the weight $`z^{\otimes n}`$
is constant on $`T_p`$, giving the last bound by (4).
The vector $`b_i=p_i/z_i`$ on the support of $`p`$, extended
by zeros, fulfills $`\max_{y\in\mathcal Q(G)}b\cdot y=1`$
by the tangent condition. Thus there is a probability
distribution on cliques covering $`i`$ with probability at least
$`b_i`$ by linear programming duality. Draw $`n`$ independent
cliques. Their product meets the type in an independent set of
$`Z_n`$ of expected size at least
$`|T_p|\prod_{i:p_i>0} b_i^{np_i}`$. The elementary multinomial
bound gives the first inequality.

### Regularization for an arbitrary graph

Write $`b_\mathbb F(G,w)`$ for the supremum of $`w\cdot z`$
over (3), allowing arbitrary levels and numbers of copies.
Then
```math
 \lim_n b_\mathbb F(G^n,w^{\otimes n})^{1/n}
    =\min_{\substack{f\ \text{minimal}\\ f\le h_\mathbb F}}
                f(G,w).                                        \tag{7}
```
The same limit results if one uses only a single level.
Thus, allowing the power to grow, the ordered matrix
certificates recover the full restriction imposed by (2).

To prove this, put
```math
     D(G,w)=\sup_{K\ne\varnothing}
             \frac{\alpha_{w\otimes\mathbf1}(G\boxtimes K)}
                  {h_\mathbb F(K)} .
```
This is precisely the supremum for a single level. Indeed, if
$`C`$ is an independent set in $`G\boxtimes K`$, its fibers
give a matrix as in (3) by pulling back a fitting matrix of
$`K`$ along $`(i,k)\mapsto k`$. When two different members
have equal or adjacent first vertices, their second vertices
must be separated. Conversely take as $`K`$ the independent
blowup of $`\overline G`$ with the given multiplicities.
The one-level matrix fits $`K`$, and pairing each vertex with
each of its own copies gives the required lower bound.

Now $`D`$ is supermultiplicative by product codes and tensoring
fitting matrices. Let $`s=\lim_n D(G^n,w^{\otimes n})^{1/n}`$,
also the supremum over $`n`$. It is finite by (4). Assume $`w`$
is nonzero so $`s>0`$. Adjoin $`(G,w/s)`$ to the family used
for (2). Any product with $`n`$ new factors and old factors
forming $`K`$ satisfies
```math
    \alpha_{w^{\otimes n}\otimes\mathbf1}(G^n\boxtimes K)
       \le s^n h_\mathbb F(K)
```
by construction, also valid for $`n=0`$. Submultiplicativity
of $`h_\mathbb F`$ gives the mixed inequalities for selection.
We get a minimal point satisfying (2) and $`f(G,w)\le s`$.
Now (4) gives the opposite bound for arbitrary levels in every
power, proving (7), with zero weights immediate.

## Fraction graphs and their complements

Write $`E_{p/q}`$ for the graph on residues modulo $`p`$ in
which distinct vertices are adjacent if their cyclic distance
is less than $`q`$, for positive integers $`p\ge2q`$.
Work over any fixed infinite field.

**Theorem.** Every minimal point satisfying (2) has
```math
 f(E_{p/q})=p/q,\qquad
 f(\overline{E_{p/q}})=p/\lfloor p/q\rfloor .                    \tag{8}
```
Both values equal the fractional clique cover bound. The point
is the same for all $`p,q`$. In addition the hypotheses of
(5) and (6) hold for each of the following graphs.

* Any graph with a cyclic order such that for each edge the
  vertices on at least one of the two closed arcs joining the
  ends form a clique. This includes all $`E_{p/q}`$.
* Every complement of a cycle of length at least four.

### Unweighted proof

We use one copy per vertex, with distinct levels given by a
total order. In both cases we construct a matrix in (3) and
a clique of the same size $`r`$ as its rank bound. The
construction assigns a column $`v_i`$ in dimension $`r`$ to
each vertex and selects a row functional equal to one on
$`v_i`$ and zero on the columns of all later neighbors.
Equation (4) gives $`f\ge p/r`$, and the uniform average of
the translates of the clique covers every vertex to weight
$`r/p`$, giving $`\kappa\le p/r`$.

For $`E_{p/q}`$, use the natural order and $`r=q`$ dimensions.
Give vertex $`j`$ a Vandermonde column $`v_j`$ at a parameter
assigned to the class $`j\bmod(p-q)`$, using distinct field elements
for distinct classes. For $`i<j`$ adjacent, $`j-i`$ is
in $`[1,q-1]`$ or $`[p-q+1,p-1]`$, so its residue modulo
$`p-q`$ lies in $`[1,q-1]`$ and is nonzero. Thus there are
at most $`q-1`$ distinct columns of later neighbors, excluding
$`v_i`$. By Vandermonde independence there is a row functional
equal to one on $`v_i`$ and zero on these columns. Use these
row-column evaluations for $`A`$. Consecutive $`q`$ vertices
give a clique.

For the complement write $`p=dq+s`$, $`0\le s<q`$.
Use dimension $`d`$ with basis $`e_0,\ldots,e_{d-1}`$.
Vertex $`iq+j`$ for $`0\le i<d,\ 0\le j<q`$ receives column
$`e_i`$, and each remaining vertex $`dq+j`$ for $`0\le j<s`$
receives the all-ones column. Process layers $`j=0,\ldots,q-1`$
in order. Within layer $`j`$, process $`iq+j`$ in order of
increasing $`i<d`$, followed by $`dq+j`$ if $`j<s`$.

For $`iq+j`$ with $`0<i<d`$, use row $`e_i^*-e_{i-1}^*`$.
It gives one on its own column and kills all extra columns.
Later columns from block $`i`$ are within distance $`q-1`$.
Later columns from block $`i-1`$ have residue $`j'>j`$ and
are within distance $`q+j-j'<q`$. For $`i=0`$, use $`e_0^*`$.
Later extra columns $`dq+j'`$ have $`j'\ge j`$, giving cyclic
distance at most $`s-j'+j<q`$. For extra vertices $`dq+j`$
use row $`e_{d-1}^*`$. The remaining extra columns are within
distance $`q-1`$, as are the later columns of block $`d-1`$
since they have residues $`j'>j`$. This verifies every directed
zero in the complement. The multiples $`0,q,\ldots,(d-1)q`$
give a clique there.

### The cyclic order condition

Consider an extreme point $`z\ne0`$ of $`\mathcal Q(G)`$.
Either $`z`$ is a singleton indicator or $`\sum_i z_i\ge2`$.
To see this, consider all cliques of mass one, of which there
must be at least one. Their union $`U`$ and intersection $`I`$
satisfy $`z(U)+z(I)\ge2`$, a weighted form of
[Hajnal's clique lemma](../references.md#ordered-matrices).
Indeed, on adding a new tight clique $`K`$, the set
$`I\cup(K\cap U)`$ is a clique, since every vertex in $`I`$
is adjacent to all other vertices in $`U`$. Thus
$`z(I\setminus K)\le 1-z(K\cap U)=z(K\setminus U)`$,
proving the inequality by induction. If $`\sum_i z_i<2`$,
some positive coordinate $`i`$ belongs to every tight clique.
The singleton indicator at $`i`$ satisfies all the same active
equalities as $`z`$, so must coincide with it by extremality.

Singleton indicators have immediate rank-one matrices. Otherwise
write $`z_i=d_i/r`$ with nonnegative integral $`d_i`$, positive
integral $`r`$ and $`S=\sum_i d_i\ge2r`$, using rationality of
the vertices of the polytope. In the given cyclic order replace
$`i`$ by $`d_i`$ consecutive vertices on the circle of size $`S`$.
Any two copies of one original vertex, or copies of the ends
of an edge of $`G`$, lie on an arc with at most $`r`$ positions
because its original vertices form a clique. Such pairs are
therefore adjacent in $`E_{S/r}`$. The matrix constructed above
for this fraction graph gives exactly (3) with the required
multiplicities, proving (5) and (6).

### Complements of cycles

Let $`G=\overline{C_m}`$, $`a=\lfloor m/2\rfloor`$.
The stable set polytope of $`C_m`$ is given by
```math
         y\ge0,\qquad y_i+y_{i+1}\le1,\qquad
                       \sum_i y_i\le a.
```
For completeness consider any extreme point. If a coordinate
vanishes, the remaining path has an integral edge relaxation
and the sum constraint is redundant, by pairing consecutive
vertices on that path and bounding any leftover by one.
Integrality follows by perturbing any fractional component of
tight edges alternately in the two directions. This also works
on the whole cycle for even $`m`$, where the sum inequality
is redundant. For odd $`m`$, full support would require at least
$`m-1`$ tight edges. These give a path with alternating values
$`t,1-t,\ldots,t`$, of sum $`a+t>a`$, impossible.
Thus every extreme point is integral, as asserted.

It follows that $`\mathcal Q(G)`$ is the downward convex hull
of the edge indicators of $`C_m`$ and the vector $`\mathbf1/a`$.
Indeed $`z\in\mathcal Q(G)`$ means that $`z\ge0`$ and the
maximum of $`z\cdot y`$ over the displayed polytope is at most
one. Linear programming duality gives exactly the stated hull.
An edge indicator gives a rank-one matrix since the two
ends are separated in $`G`$. The vector $`\mathbf1/a`$ is
provided by the construction for $`\overline{E_{m/2}}`$.
Decreasing a rational multiplicity ratio can be implemented
by taking sufficiently many direct sums at the same levels
and deleting copies. Here the edge indicators can be used
at level zero and $`\mathbf1/a`$ uses $`m`$ levels, so one
can take $`L=m-1`$ in (5) and (6).

### Further graphs from rank two

There is a simple exact criterion for (3) in rank at most two
with one copy of each vertex and all levels distinct. Given
a total order, identify every pair of later neighbors of each
vertex, taking the equivalence relation generated by these
identifications. The criterion is that all the resulting
classes be independent. Indeed, in a rank-two factorization
the later neighbor vectors are on a common line in the kernel
of the vertex's row functional. Endpoints of edges cannot
lie on a common line. Conversely, assign a different line to
each class, possible over an infinite field. Take a nonzero
vector on each line and use functionals killing the prescribed
line of later neighbors and equal to one on their own vectors.
An empty later neighborhood imposes no restriction.

Such graphs are triangle-free by triangularity on cliques.
They satisfy (5) and (6). In fact each extreme point of
$`\mathcal Q(G)`$ has coordinates in $`\{0,1/2,1\}`$.
On the fractional coordinates each connected component of
tight edges must contain an odd cycle, since otherwise one can
perturb alternately on its two parts in either direction.
An odd cycle forces value one half throughout its component.
Vertices of value one are independent and separated from the
fractional part. Restrict the rank-two construction to the
vertices of value one half. Each vertex of value one can be
assigned two copies using both basis vectors and their dual
functionals, since there are no further required zeros.

This class has unbounded chromatic number. For example take the
shift graph on pairs $`i<j`$ from $`\{1,\ldots,m\}`$, joining
$`(i,j)`$ to $`(j,k)`$ when $`i<j<k`$. Order the pairs by first
entry, breaking ties arbitrarily. Later neighbors have a common
first entry, and each first-entry class is independent. In a
proper coloring by $`s`$ colors, let $`S_i`$ be the colors
of pairs starting at $`i`$. For $`i<j`$, the color of
$`(i,j)`$ belongs to $`S_i\setminus S_j`$, so $`m\le2^s`$.

## Explicit additional factors

There is a general convergence statement for the
[capacity ratio](minimal-spectrum.md#a-canonical-sequence-of-auxiliary-graphs)
```math
 R(G,Y)=\sup_K\frac{\Theta(G\boxtimes K)}{\Theta(Y\boxtimes K)}
```
of nonempty finite graphs, with $`K`$ nonempty and finite.
Suppose $`G`$ is vertex-transitive on $`p`$ vertices. Put
$`Z_n=\overline{G^n}`$ and $`K_n=Y^{n-1}\boxtimes Z_n`$.
Then with $`R=R(G,Y)`$ and $`n\ge2`$,
```math
 R\ \ge\ \frac{\Theta(G\boxtimes K_n)}{\Theta(Y\boxtimes K_n)}
 \ \ge\ \left(\frac{p^n}{R\Theta(Y^n\boxtimes Z_n)}\right)^{1/(n-1)}
 \ \longrightarrow\ R.                                         \tag{9}
```
Indeed take $`g`$ minimal and minimizing on $`G\boxtimes K_n`$.
The ratio is at least $`g(G)/g(Y)`$, and the diagonal code
gives
```math
  p^n\le g(G)^n g(Z_n)
       = (g(G)/g(Y))^{n-1}\Theta(G\boxtimes K_n).
```
Use $`\Theta(G\boxtimes K_n)\le R\Theta(Y^n\boxtimes Z_n)`$.
The limit follows from
$`\Theta(Y^n\boxtimes Z_n)^{1/n}\to p/R`$ by the cited
transitive ratio formula.

For either graph in (8), take $`Y=K_1`$. By (8) and
[the spectral expression for ratios](minimal-spectrum.md#profiles-of-additional-factors),
$`R=p/r`$ for the indicated rank bound $`r`$.
Using the scalar matrix with $`L=p-1`$ in (4) gives
```math
 r^n\le\Theta(Z_n)\le B_n(p-1)r^n,\qquad
 \frac{\Theta(G\boxtimes Z_n)}{\Theta(Z_n)}
      \ge\frac{p}{r}\, B_n(p-1)^{-1/(n-1)} .                     \tag{10}
```
The lower bound on $`\Theta(Z_n)`$ uses a clique of size $`r`$
in $`G`$. Setting $`q=2`$ proves (1).

In particular $`G=C_7`$, $`n=256`$ give
$`B_n(6)\le1537 < (26/25)^{255}`$, since the binomial theorem
gives $`(26/25)^{20}>2`$. The ratio is strictly above
$`175/52`$, whereas the [Lovász number](minimal-spectrum.md#a-seven-cycle-calculation)
is below $`161/48<175/52`$, using
$`\cos(\pi/7)<\cos(3/7)\le1-(3/7)^2/2+(3/7)^4/24<23/25`$.
This proves strict supermultiplicativity with the stated
additional factor, without an evaluation of its individual
capacity.

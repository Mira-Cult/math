# The Mycielski construction and the graph spectrum

The [cycle ratio argument](ordered-rank.md) gives a minimal
spectral point agreeing with the fractional clique cover on
every cycle. We use the same point to answer a question about
the Mycielski construction. We also prove strict capacity
growth for a family including all the
[algebraic examples](algebraic-values.md), even those whose
capacities cannot be attained in finite length.

Csonka and Simonyi ask in
[§5, problem 5](https://arxiv.org/pdf/2312.09224v1#page=27)
whether $`\mathrm{AS}\subseteq\mathcal C_{\mathrm{Myc}}`$.
In their distinguishability convention, this asks whether for
every graph spectral point the value on a Mycielskian is determined
by the value on the original graph. **The answer is no.** We give
a continuum of counterexamples, all using the same two input graphs.
The capacity question in their problem 4 is separate. Our result
on strict growth addresses that question for the ordinary
construction under an additional hypothesis.

## Conventions and statements

Use finite simple confusability graphs $`G`$ and write
```math
                 J(G)=\overline{M(\overline G)}
```
for the complement of the ordinary Mycielskian of the complement.
There are base and shadow copies of each vertex and a single apex.
The base induces $`G`$. A base vertex and a shadow are separated
exactly when their original vertices are separated, meaning
distinct and nonadjacent in $`G`$. Shadows form a clique. The
apex is separated from every shadow and adjacent to every base
vertex. A vertex map preserving separation extends to such a map
on $`J`$ by preserving the levels and sending apex to apex.

We use the [spectral points](minimal-spectrum.md#profiles-of-additional-factors)
for disjoint union and strong product. Thus the parameter on a
distinguishability graph $`D`$ in the notation of Csonka and
Simonyi is $`f(\overline D)`$. This exchanges disjoint union
with complete join, strong product with disjunctive product and
separation-preserving maps with homomorphisms.

**Theorem.** Let $`X`$ be the graph on the 32 odd-weight binary
vectors of length six with distinct vertices adjacent exactly
when their binary dot product is one. Write $`I_d`$ for the
edgeless graph on $`d`$ vertices. There is a spectral point $`h`$
with
```math
    h(X)=h(I_7)=7,\qquad
    h(J(X))<7+1/7=h(J(I_7)).                                    \tag{1}
```
A continuum of distinct points even satisfy the two equalities
at the input and the strict comparison
$`h(J(X))<h(J(I_7))`$. We do not require these interpolated points
to be minimal.

## A bound from the three levels

For the proof let $`f`$ be a spectral point multiplicative on
lexicographic products, so [its weighted extension](minimal-spectrum.md#spectral-norms-and-vertex-weights)
is an absolute monotone norm. Fix a nonempty $`G`$, put
$`t=f(G)\ge1`$ and write $`N(a)`$ for this norm on $`J(G)`$
with the three nonnegative weights $`a=(a_B,a_S,a_A)`$
constant on the base, shadows and apex, respectively. Let
```math
       U_f=\{x\ge0:x\cdot a\le N(a)\ \text{for all }a\ge0\}.
```
This compact convex set contains each coordinate vector and
$`N(a)=\max_{x\in U_f}x\cdot a`$ by norm duality and absoluteness.
Every $`x\in U_f`$ satisfies
```math
           x_B+x_S\le t,\qquad x_B+t x_A\le t,\qquad x_S\le1.    \tag{2}
```
The first follows by forgetting the levels after deleting the
apex. This is a separation-preserving map to $`G`$.
The second follows by deleting the shadows and using the weighted
join identity, since the remaining graph joins $`G`$ to an apex
of weight $`t`$. The last uses the shadow clique.
Adding these inequalities with coefficients $`1-1/t,1/t,1/t`$
gives
```math
             f(J(G))\le t+1/t .
```

Let $`F(G,P)`$ denote the logarithmic probabilistic refinement
of $`f`$. Use base-two logarithms in this section. For a
distribution $`P`$ on $`J(G)`$ let $`p`$ be its marginal on
the three levels. We claim
```math
 F(J(G),P)\le H(p)+\max_{x\in U_f}\sum_j p_j\log x_j,             \tag{3}
```
omitting terms with $`p_j=0`$.
Indeed let $`x`$ maximize the sum of logarithms. It is positive
on the support of $`p`$ since $`U_f`$ contains a positive vector.
The tangent condition with $`a_j=p_j/x_j`$ there, zero elsewhere,
gives $`N(a)=a\cdot x=1`$. The weighted formula for $`f`$ yields
```math
      2^{F(J(G),P)}\prod_{j:p_j>0} a_j^{p_j}\le N(a),
```
by continuity from positive weights. Taking logarithms gives (3).

Now let $`f_1,f_2`$ be two such points. By
[Vrana, Theorems 1.1 and 1.2](https://arxiv.org/pdf/1903.01857v1)
for $`0<\lambda<1`$ the combination
```math
     F_h=\lambda F_1+(1-\lambda)F_2,\qquad
     h(Y)=\max_P 2^{F_h(Y,P)}
```
defines a spectral point, with the empty graph assigned zero.
Put $`t_i=f_i(G)`$, $`d=t_1^\lambda t_2^{1-\lambda}`$.
We show that if $`t_1\ne t_2`$, then
```math
                         h(J(G))\lt d+1/d .                        \tag{4}
```

Choose a maximizing $`P`$ for $`h(J(G))`$, and maximizing
$`x^i`$ in (3) for each $`f_i`$ and this same marginal $`p`$.
Write $`x_j=(x^1_j)^\lambda(x^2_j)^{1-\lambda}`$.
By (3) and the entropy inequality,
```math
          h(J(G))\le 2^{H(p)}\prod_{j:p_j>0}x_j^{p_j}
                   \le x_B+x_S+x_A .
```
Hölder applied to (2) gives
```math
              x_B+x_S\le d,\quad x_B+d x_A\le d,\quad x_S\le1.
```
Thus the sum is at most $`d+1/d`$. Equality would force
all three inequalities tight, since $`d>1`$. In particular
$`x^1_S=x^2_S=1`$ and
$`x^i_B+x^i_S=t_i`$ for both $`i`$.
Equality in the first application of Hölder would make the
two vectors $`(x^i_B,x^i_S)`$ proportional, forcing
$`t_1=t_2`$. This proves (4).

## Two points with a common value on the Mycielskian of $`I_7`$

Take $`f_1`$ minimal and dominated by fitting rank over an
infinite field of characteristic two, as in
[the ordered matrix argument](ordered-rank.md#notation).
Take $`f_2(G)=\kappa(G,\mathbf1)`$, the fractional clique cover.
The latter is a spectral point multiplicative also on lexicographic
products. Indeed the preimage of a clique under a separation-preserving
map is a clique, and the cover program is additive on disjoint unions.
For either product, products of clique covers give the upper bound,
and products of feasible dual weights give the lower bound since
any clique projects to an outer clique and meets each fiber in
an inner clique.

The [binary graph computation](algebraic-values.md#the-binary-pair)
shows
```math
    f_1(X)=6,\qquad f_2(X)=8.
```
The first uses independence and the binary matrix of rank at
most six. For the second, $`X`$ is vertex-transitive with
clique number four. Averaging a maximum clique gives the upper
bound, and constant dual weights $`1/4`$ give the lower bound.

For every integer $`d\ge2`$ both points satisfy
```math
                    f_i(J(I_d))=d+1/d .                         \tag{5}
```
They have the common upper bound by (2), and $`f_1\le f_2`$.
For the matching lower bound use an ordered matrix of rank
at most $`d`$ on copies of the vertices. Give each shadow one
copy, each base vertex $`d-1`$ copies, and the apex one.
Order the levels as shadows, base, apex. In dimension $`d`$
take the following columns and rows.

* Shadow $`i`$ has column $`e_i`$ and row $`e_i^*`$.
* Base $`i`$ has, for $`j\ne i`$, column $`e_j`$ and
  row $`e_j^*-e_i^*`$.
* The apex has column $`\mathbf1`$ and row $`e_1^*`$.

These give identity blocks on copies of each vertex and all
required forward and equal-level zeros. In particular shadow
$`i`$ kills every base copy of $`i`$, and every base row
kills the apex. Thus (4) of the
[ordered matrix inequality](ordered-rank.md#an-ordered-matrix-inequality)
gives $`f_1(J(I_d))\ge (d+d(d-1)+1)/d`$, proving (5).

Choose $`\lambda`$ by $`6^\lambda8^{1-\lambda}=7`$.
On every vertex-transitive graph the uniform distribution
maximizes each probabilistic refinement by concavity and
automorphism invariance. Thus $`h(X)=7`$. Also $`h(I_7)=7`$
by normalization and additivity. The inequality $`f_1\le f_2`$
on all graphs gives $`F_1\le F_2`$ by the definition on
restricted powers. Therefore (5) implies that any maximizing
distribution for $`f_1(J(I_7))`$ maximizes both refinements.
So $`h(J(I_7))=7+1/7`$, while (4) gives the strict inequality
for $`J(X)`$. This proves (1).

For the continuum assertion use also the Lovász point
$`\vartheta`$. It takes value eight on $`X`$. Indeed the
[binary matrix bound on the complement](algebraic-values.md#the-binary-pair)
gives $`\vartheta(\overline X)\le4`$ by its positive semidefinite
certificate with diagonal one, zeros at separated pairs and
lower bound $`J/4`$ for the all-ones matrix $`J`$. The diagonal
code of size 32 and $`\vartheta(X)\le\kappa(X,\mathbf1)`$
give equality. Interpolate using
```math
           \lambda F_1+(1-\lambda-\epsilon)F_2
                                      +\epsilon F_\vartheta .
```
All these points still have value seven on the two inputs.
The strict output comparison persists for all sufficiently
small $`\epsilon>0`$ by continuity of the maximum on a compact
simplex. They are distinct since on $`C_5`$ the first two
points are $`5/2`$ by the
[fraction graph result](ordered-rank.md#fraction-graphs-and-their-complements),
whereas $`\vartheta(C_5)=\sqrt5`$, and again uniform distributions
maximize. This answers the spectral inclusion question.
The examples are nonminimal, since replacing the positive
coefficient of $`F_2`$ by additional weight on $`F_1`$ gives
a pointwise smaller spectral point, strictly so on $`X`$.

## Strict growth without finite attainment

Csonka and Simonyi prove
$`\Theta(J(G))>\Theta(G)`$ for graphs attaining capacity
in finite length. Their [§5, problem 4](https://arxiv.org/pdf/2312.09224v1#page=27)
asks, in particular, about removing that hypothesis. See also
[Lavi and Sason, §8, item 2](https://arxiv.org/pdf/2509.24600v3#page=44).
We give a sufficient condition which allows entire families of
nonattaining examples. We use ordinary strong-product codes with
no weights in this section.

Suppose $`G`$ is a disjoint union of nonempty graphs
$`G_0,\ldots,G_{s-1}`$, called parts. A **pattern** is a
nonzero vector $`b`$ of nonnegative integers counting how many
positions of each part to use, together with a nonempty code
of size $`N_b`$ on $`\boxtimes_i G_i^{b_i}`$.
Put $`l_b=\sum_i b_i`$. For any nonempty finite menu of such
patterns and any probability distribution $`\rho`$ on that menu,
let
```math
 \begin{split}
    p_i&=\sum_b\rho_b b_i/l_b,\\
    T&=2^{H(p)+\sum_b(\rho_b/l_b)\log_2 N_b},\qquad
    m=sLN,\\
    L&=\max_b l_b,\qquad
    N=\min\{\max_b N_b,\max_i\chi(\overline{G_i})\}.
 \end{split}
```
Here $`H`$ is entropy in bits and $`\rho_b`$ is the proportion
of **positions** in pattern $`b`$.

**Theorem.** One has
```math
       \Theta(G)\ge T,\qquad
       \Theta(J(G))\ge(T^m+1)^{1/m}.                            \tag{6}
```
In particular, if the first bound is exact for any such menu
and distribution then $`J`$ strictly increases capacity.

### Coding proof

Assume $`\rho`$ rational first. On $`k`$ blocks of length
$`m`$ take $`km\rho_b/l_b`$ instances of each pattern, using
$`k`$ through multiples making these integers. Place the part
labels in any order in the $`km`$ positions with counts
$`km p_i`$. For this labeling choose deterministically a partition
of the positions among the prescribed pattern instances, matching
their part labels. Use each instance's code independently.
Different labelings already separate, and the same labeling
aligns each instance of the chosen codes. This gives
```math
       \binom{km}{(km p_i)_i}
                 \prod_b N_b^{km\rho_b/l_b}                    \tag{7}
```
words, with limiting $`(km)`$-th root $`T`$.

We can change exactly one letter in every block to its shadow
without losing any separations between messages. The choice
has two steps. First use only the part labels, then use codeword
information as in the checksum argument of
[Csonka and Simonyi, Lemma 3](https://arxiv.org/pdf/2312.09224v1#page=5).

In each block partition its positions into $`s`$ fixed groups
of size $`LN`$, indexed by residues modulo $`s`$. Select the
group whose index is the sum of the block's part labels
modulo $`s`$. If two labelings differ in a block at just one
position, they select disjoint groups there. If they differ
in at least two positions in a block, at most one of the
differences can be shadowed by both messages. Thus the
separation from different labelings survives **any** choice
of one shadow in each selected group.

For a fixed labeling, each block can be assigned $`N`$
different pattern instances meeting its selected group, with
no instance assigned to two blocks. Indeed any $`j`$ blocks
have $`jLN`$ selected positions and each instance uses at
most $`L`$ positions, so these blocks see at least $`jN`$
instances. This is Hall's condition with $`N`$ copies of each
block. Fix such an assignment and order each block's assigned
instances by $`0,\ldots,N-1`$. For each assigned instance
fix one of its positions in the selected group as a candidate.

Associate a residue modulo $`N`$ to each assigned instance
as a function of its codeword. We require only that codewords
separated at the candidate position have different residues.
If $`N=\max_b N_b`$, use the index in the code. Otherwise use
the color of the letter at the candidate in a fixed proper
coloring of the corresponding $`\overline{G_i}`$ with at most
$`N`$ colors. In each block sum the residues of its assigned
instances modulo $`N`$. Mark the candidate of the instance at
that index in the block order, changing just its letter to a
shadow. Suppose two messages with the same labeling fail to
separate. Each instance whose codeword differs must contain a
position marked by **both** messages, since otherwise an
original separation persists. Such an instance must be assigned
to a block and its common mark can only be in that block.
At most one assigned codeword can therefore differ in any
block. If exactly one does, its codewords are separated at its
candidate, since this is the only position in the instance
where an original separation can have been lost. Thus the two
sums differ modulo $`N`$ and the marks cannot coincide, a
contradiction. This proves
independence of the lifted code.

Let $`U`$ be the induced subgraph of $`J(G)^m`$ on words
using one shadow and otherwise base letters. By (7),
$`\Theta(U)\ge T^m`$. The word consisting entirely of the
apex is separated from all of $`U`$. Hence
```math
 \Theta(J(G))^m\ge\Theta(U\sqcup K_1)=\Theta(U)+1\ge T^m+1 .
```
The equality follows by the spectral minimum or by expanding
powers of the disjoint union. Continuity in $`\rho`$ proves
(6) without a rationality hypothesis.

### Applications to nonattaining capacities

If the parts have capacities $`c_i`$ attained in some finite
lengths and $`\Theta(G)=\sum_i c_i`$, use pure patterns at those
lengths with $`\rho_i=c_i/\sum_j c_j`$. Then $`T=\Theta(G)`$
by the entropy identity. This applies, for example, to the
nonattaining graph $`K_1\sqcup C_5`$ and to the polynomial
family in [Lavi and Sason, Theorem 5.2](https://arxiv.org/pdf/2509.24600v3#page=31).
Indeed, in that family the factors have a common tight Lovász
bound and attain capacity in length one or two. For a Kneser
graph $`K(n,r)`$ with $`n\ge 2r`$, the intersecting family
through one point matches the stated bound, by
[Theorem 2.23](https://arxiv.org/pdf/2509.24600v3#page=16).
For $`n<2r`$ the graph is edgeless, so all vertices form a
code attaining its Lovász bound. For the self-complementary
graphs use the
diagonal code in the square together with the stated square-root
bound. Each monomial copy is then a part with capacity attained
in length two, and additivity on these parts follows by matching
the Lovász upper bound.

The [complementary pair construction](algebraic-values.md#complementary-pairs)
also satisfies the hypothesis for strict growth, even when
the individual part capacities fail to add up to the total.
Use the notation of that construction with paired graphs $`X,Y`$
on $`N_0`$ vertices and interval $`[a,N_0/b]`$. Let $`G=P(X,Y)`$
for any nonzero polynomial with nonnegative integer coefficients.
Use each copy of a monomial $`X^{u_i}Y^{v_i}`$ as a part, and
put $`e_i=u_i-v_i`$. For a minimizing $`t`$ in that interval set
```math
     c_i=t^{u_i}(N_0/t)^{v_i},\qquad
     T_0=\sum_i c_i=\Theta(G),\qquad p_i=c_i/T_0.
```
If $`a=N_0/b`$, the pure patterns already suffice. Otherwise
differentiation with respect to $`\log t`$ gives
```math
      \sum_i p_i e_i
       \begin{cases}
          =0&\text{at an interior minimum},\\
          \ge0&\text{at the left endpoint},\\
          \le0&\text{at the right endpoint}.
       \end{cases}
```
The probability simplex cut out by the corresponding equality
or inequality is a rational polytope. Express $`p`$ as a convex
combination, with coefficients $`\rho_b`$, of its rational
vertices $`b/l_b`$, clearing denominators to obtain integer
patterns. Each pattern has an available code of size
$`\prod_i c_i^{b_i}`$. Indeed the mixed-product formula pairs
off all possible opposite factors. At an interior minimum no
unpaired factors remain, and at an endpoint all unpaired
factors attain the prescribed value there. Thus
```math
     \log_2 T=H(p)+\sum_i p_i\log_2 c_i=\log_2 T_0 .
```
Equation (6) proves strict growth for all these graphs. The
connected regular replacements in the algebraic construction
have separation-preserving maps in both directions with the
original graphs, so the conclusion passes to those replacements
as well.

The proof uses a fixed finite pattern menu. It leaves strict
capacity growth open here for arbitrary graphs without such
a description, including the seven-cycle.

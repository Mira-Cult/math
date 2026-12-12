# A constant-factor comparison of Schrijver and Lovász numbers on strong powers

Requiring
entrywise nonnegativity in the Lovász program can lower its
one-copy value. We show that for every fixed graph the loss
is bounded by a constant factor on **all** strong powers. This
also holds with any fixed product weights. We give a uniform
polynomial comparison on empirical types. Neither conclusion
identifies Shannon capacity with a semidefinite bound.

## Statement

Let $`G=(V,E)`$ be a nonempty finite simple graph, with
$`q=|V|`$. Write $`G^n=G^{\boxtimes n}`$ for its strong power.
Two distinct words are adjacent if in every coordinate the two
letters are equal or adjacent. For positive vertex weights $`w_i`$
write $`r_i=\sqrt{w_i}`$ and set
```math
 \vartheta(G,w)=\max\{r^\top Xr:X\succeq0,\quad
       \operatorname{Tr}X=1,\quad X_{ij}=0\ (\{i,j\}\in E)\}.
```
Matrices are real symmetric. Add $`X_{ij}\ge0`$ for all entries
to define $`\vartheta'(G,w)`$. With unit weights these are the
[Lovász and Schrijver programs](../references.md#schrijver-numbers).
The normalized indicator of an independent set gives a feasible
rank-one matrix in the unweighted case. Thus $`\vartheta'(G)`$
bounds the independence number, and the exponential rate of
$`\vartheta'(G^n)`$ bounds Shannon capacity.

**Theorem.** For each fixed $`G,w`$ there is a constant $`c>0`$
such that for every $`n\ge1`$,
```math
 c\,\vartheta(G,w)^n
     \le \vartheta'(G^n,w^{\otimes n})
     \le \vartheta(G^n,w^{\otimes n})=\vartheta(G,w)^n.
                                                               \tag{1}
```
In particular the regularized Schrijver number equals the Lovász
number. This answers the regularization question posed for
classical confusability graphs by [Wang and Duan, §V](../references.md#schrijver-numbers).
The lower bound follows from a stronger assertion about
correlations, which permits restriction to types. A
[dual corollary](#the-dual-conclusion-for-szegedy-numbers)
treats Szegedy numbers on disjunctive powers.

## Making a correlation nonnegative

A correlation is a positive semidefinite matrix with unit diagonal.
Let $`B`$ be a correlation vanishing on edges of $`G`$, and suppose
$`B\succeq P`$ for a positive semidefinite matrix $`P`$ with
strictly positive entries. We claim that, for all $`n\ge1`$, there
is an entrywise nonnegative correlation $`B_n`$ vanishing on edges
of $`G^n`$ with
```math
 B_n\succeq \frac{P^{\otimes n}}{(q+1)2^m},\qquad
 m=\left\lceil q\log(1+1/\eta)\right\rceil,\qquad
 \eta=\min_{i,j}P_{ij}.
                                                               \tag{2}
```
Here and below all logarithms are natural. It suffices to treat
$`q\ge2`$, since for one letter the identity works.

Put $`L=B-I`$, let $`|L|`$ denote its entrywise absolute value
and take $`\delta=1/q`$. Both $`I+L`$ and $`I+\delta|L|`$ are
positive semidefinite. Indeed $`|L|`$ has row sums at most $`q-1`$.
Move along
```math
                     T(x)=(1-x)I+xP,\qquad 0\le x\le1.
```
For $`0<h\le1-x`$ and $`T=T(x)`$, put
$`\Phi=T+hL`$. Then
```math
      \Phi=T(x+h)+h(B-P)\succeq T(x+h).
```
We construct a matrix $`F`$ for a step of size $`h`$ with two
properties. It is entrywise nonnegative and zero on the diagonal
and edges of $`G^n`$, and
```math
            F\succeq T(x+h)^{\otimes n}-d\,T(x)^{\otimes n}.
                                                               \tag{3}
```
The cost $`d`$ will be independent of $`n`$.

**Initial steps.** Start at zero and take $`m`$ successive
steps with $`h=\delta(1-x)`$. Set
```math
 \Psi=T+h|L|,\qquad
 F=\Phi^{\otimes n}+\Psi^{\otimes n}-2T^{\otimes n}.
```
Expanding both products, the terms with no marked factor $`L`$
or $`|L|`$ cancel. Each remaining summand from $`\Phi`$ is
matched by its absolute value from $`\Psi`$, since $`T`$ is
entrywise nonnegative. Each vanishes on the required entries,
since $`L`$ is zero on all equal or adjacent pairs.
Also $`\Psi=(1-x)(I+\delta|L|)+xP\succeq0`$.
Positive semidefinite order is preserved by taking tensor
powers of positive semidefinite matrices. This proves (3)
with $`d=2`$.

**Final step.** Now take $`h=1-x=(1-\delta)^m`$.
We have $`h\le\eta/(1+\eta)`$, so $`T_{ij}\ge x\eta\ge h`$.
Consequently $`\Phi`$ is entrywise nonnegative. Set
```math
 \Psi=T+\delta h|L|,\qquad
 F=\Phi^{\otimes n}+\delta^{-1}\Psi^{\otimes n}
                     -(1+\delta^{-1})T^{\otimes n}.
```
We still have $`\Psi\succeq0`$, proving (3) with $`d=q+1`$,
and the required entries still vanish. To check entrywise
nonnegativity divide each entry by the corresponding entry of
$`T^{\otimes n}`$. With $`z_k=hL_{i_k j_k}/T_{i_k j_k}`$,
we have $`|z_k|\le1`$, and
```math
 \prod_k(1+z_k)\ge\prod_k(1-|z_k|)\ge1-\sum_k |z_k|,
 \qquad
 \prod_k(1+\delta|z_k|)\ge1+\delta\sum_k |z_k|.
```
These two estimates give the assertion.

**Combination.** Number the steps $`1,\ldots,m+1`$. Let
$`D_j=\prod_{i=1}^j d_i`$ be the cumulative cost and set
```math
                 B_n=I^{\otimes n}+\sum_{j=1}^{m+1}F_j/D_j .
```
This has the desired entries. In (3) the negative term divided
by $`D_j`$ cancels the preceding positive term, beginning with
$`I^{\otimes n}`$. Thus $`B_n\succeq P^{\otimes n}/D_{m+1}`$,
proving (2).

## Application to the weighted programs

Let $`\mathcal K(G)`$ consist of the vectors
$`x_i=\langle h,v_i\rangle^2`$ for unit vectors $`h,v_i`$ in
a common real inner product space with $`v_i\perp v_j`$ on
edges. By signing the $`v_i`$ we can use nonnegative inner
products with $`h`$. Equivalently, putting $`a_i=\sqrt{x_i}`$,
there is a correlation $`B`$ vanishing on edges with $`B\succeq aa^\top`$.
Indeed this is exactly positivity of the Gram matrix including
$`h`$. The set is compact by this description and convex by
taking direct sums. More precisely, for two representations
and $`0\le s\le1`$ use the handle
$`\sqrt{s}h\oplus\sqrt{1-s}h'`$. At vertex $`i`$ use a unit
vector in the span of $`v_i\oplus0,0\oplus v'_i`$ in the direction
of the projection of that handle, choosing either vector if the
projection is zero. The squared inner product becomes
$`s x_i+(1-s)x'_i`$.

We have
```math
                \vartheta(G,w)=\max_{x\in\mathcal K(G)}w^\top x.
                                                               \tag{4}
```
Indeed take a feasible matrix with Gram vectors $`d_i v_i`$,
where $`d_i\ge0`$, $`\sum_i d_i^2=1`$. For a zero vector take
$`v_i`$ in a fresh orthogonal direction. The square root of the
objective is the norm of $`\sum_i r_i d_i v_i`$. Project onto
a maximizing unit vector and apply Cauchy–Schwarz to bound this
norm by $`\sqrt{w^\top x}`$. Conversely sign the $`v_i`$ as
above and take $`d_i=r_i\sqrt{x_i}/\sqrt{w^\top x}`$ whenever
the denominator is positive. Projection onto $`h`$ then gives
the reverse inequality.

Choose maximizing $`x`$ and let $`\lambda=w^\top x`$.
On the support of $`x`$, apply (2) with $`P=aa^\top`$.
With $`D=\operatorname{diag}(d)`$ as in the reverse inequality,
```math
        X_n=D^{\otimes n}B_nD^{\otimes n}
```
extended by zeros is feasible for the weighted Schrijver program.
By (2) its objective is at least
$`c (r^\top D a)^{2n}=c\lambda^n`$, where $`c`$ is the reciprocal
of the denominator in (2). In particular, for unit weights, the
correlations on the support satisfy
```math
          B_n\succeq c\,\lambda^n d^{\otimes n}(d^{\otimes n})^\top
                                                               \tag{5}
```
for a fixed positive unit vector $`d`$.

For completeness the dual of the weighted Lovász program gives
$`Y\succeq rr^\top`$ with diagonal $`\lambda`$ and zero entries
on distinct nonadjacent pairs. Indeed its objective minimizes
the common diagonal subject to these conditions, using the
edge entries as free multipliers. The normalized identity is
strictly feasible for the primal and its optimum is finite,
so semidefinite duality gives attainment. Then $`Y^{\otimes n}`$
is dual feasible on the strong power, with diagonal $`\lambda^n`$.
The tensor power of a primal optimizer attains the same value.
This proves (1).

## Uniform comparison on empirical types

Let $`p`$ be any probability vector with $`np_i`$ integral,
$`T_p`$ the set of words with these letter counts,
$`G_p=G^n[T_p]`$, and $`H(p)=-\sum_i p_i\log p_i`$.
Write
```math
       f_G(p)=H(p)+\max_{x\in\mathcal K(G)}\sum_i p_i\log x_i ,
```
omitting zero frequencies. A positive frequency at $`x_i=0`$
gives value $`-\infty`$. Then
```math
 \frac{\exp(n f_G(p))}{2(q+1)(n+1)^{q(1+\log 2)}}
     \le \vartheta'(G_p)\le\vartheta(G_p)\le\exp(n f_G(p)).
                                                               \tag{6}
```
Thus both normalized logarithms differ from the same function
by $`O_q(\log(n+1)/n)`$, uniformly even when the type varies
with the length.

Work on the support of $`p`$. This does not affect the maximum
since one can extend by fresh orthogonal vectors at omitted
vertices. A maximizing $`x`$ exists by compactness and is positive
there, since a strictly positive vector is possible using mutually
orthogonal $`v_i`$. The derivative from $`x`$ towards any other
member of the convex set gives
$`\sum_i(p_i/x_i)y_i\le1`$ for all $`y\in\mathcal K(G)`$.
Taking unit coordinate vectors gives $`x_i\ge p_i`$. By (4)
the weights $`w_i=p_i/x_i`$ have $`\vartheta(G,w)=1`$.
On $`T_p`$ their product equals $`\exp(-n f_G(p))`$. An
optimizer on $`G_p`$ extends by zeros, so (1) gives the upper
bound.

For the lower bound, apply (2) to $`P=aa^\top`$ with
$`a_i=\sqrt{x_i}`$. Here $`\eta\ge1/n`$, so
$`2^m\le2(n+1)^{q\log 2}`$. Restrict the resulting $`B_n`$
to $`T_p`$ and divide by $`|T_p|`$. Its sum of entries is at
least
```math
     \frac{|T_p|\prod_i x_i^{np_i}}{(q+1)2^m}.
```
Finally $`|T_p|\ge\exp(nH(p))/(n+1)^q`$. Indeed under independent
sampling with law $`p`$, the prescribed counts are a mode. Moving
one count from an overrepresented letter to an underrepresented
one increases the multinomial probability, and there are at most
$`(n+1)^q`$ count vectors. This proves (6).

## A fixed loss can persist

Suppose $`w`$ is identically one and the optimal dual $`Y`$
above is entrywise nonnegative. Then
```math
              \frac{\vartheta'(G^n)}{\vartheta(G)^n}
              \quad\text{is nonincreasing in }n .
                                                               \tag{7}
```
Indeed contract the last coordinate of a Schrijver optimizer $`X`$
on $`G^{n+1}`$ against $`Y`$, forming the matrix
```math
           Z_{uv}=\sum_{i,j}Y_{ij}X_{ui,vj}.
```
It is positive semidefinite by decomposing $`Y`$ into rank-one
terms, and entrywise nonnegative. Where $`Y_{ij}\ne0`$ the
letters are equal or adjacent. Hence $`Z`$ vanishes on the edges
of $`G^n`$, and its trace is $`\vartheta(G)`$ since only equal
letters contribute on the diagonal. Its entry sum dominates that
of $`X`$ by $`Y\succeq J`$, with $`J`$ all ones. Dividing by the
trace gives (7).

Take [Best's example from Schrijver](../references.md#schrijver-numbers),
the graph $`H`$ on binary words of length six with edges at
distances one through three. If $`A_j`$ is the distance-$`j`$
matrix, put
```math
 B=I+A_4/3-2A_6/3,\qquad Q=I+A_1/6+A_2/3+A_3/4.
```
The characters $`x\mapsto(-1)^{b\cdot x}`$, in order of increasing
weight $`k`$ of $`b`$, give the eigenvalues
```math
 \begin{aligned}
 B &: (16/3,0,0,8/3,0,0,16/3),\\
 Q &: (12,10/3,0,0,4/3,2,0).
 \end{aligned}
```
Indeed the eigenvalue of $`A_j`$ is the coefficient of $`z^j`$
in $`(1-z)^k(1+z)^{6-k}`$, by summing over differences. Thus
$`B/64`$ and $`Y=(16/3)Q`$ certify $`\vartheta(H)=16/3`$
with a nonnegative dual.

By averaging under translations and coordinate permutations,
an optimizer for $`\vartheta'(H)`$ has the form
$`(I+xA_4+yA_5+zA_6)/64`$, with $`x,y,z\ge0`$. The character
of weight one gives $`5x+4y+z\le1`$. Hence the objective
$`1+15x+6y+z`$ is at most four. Equality holds with $`x=1/5`$,
$`y=z=0`$, since the smallest eigenvalue of $`A_4`$ is $`-5`$.
By (1) and (7) the ratio for $`H`$ converges to a number in
$`[c_H,3/4]`$ for some $`c_H>0`$.

In fact these limiting ratios can be arbitrarily small,
even for vertex-transitive graphs. Form $`G=H^{\vee k}`$, the
disjunctive power in which a single adjacent coordinate pair
suffices for adjacency. Then
```math
 \vartheta(G)=(16/3)^k,\qquad \vartheta'(G)=4^k,\qquad
 \frac{\vartheta'(G^n)}{\vartheta(G)^n}\le(3/4)^k
                     \quad\text{for every } n\ge1.
```
Indeed tensor products of the primal optimizers still vanish
on all edges, and $`Y^{\otimes k}`$ is a nonnegative dual for
$`\vartheta(G)`$. To see the upper bound for $`\vartheta'(G)`$,
contract the final coordinate against $`J`$. The resulting
matrix is positive semidefinite, nonnegative and vanishes on
the lower power's edges. Its entry sum is unchanged. Its trace
is at most four, since every diagonal block in the original
matrix is itself Schrijver feasible after normalization whenever
its trace is positive. Induction proves the bound. Now apply
(7) to the **strong** powers of this $`G`$.

## The dual conclusion for Szegedy numbers

Define $`\vartheta^+(G,w)`$ by requiring entrywise
nonnegativity of $`Y`$ in the weighted Lovász dual above.
For unit weights see [Cubitt et al., Definition 5](../references.md#schrijver-numbers).
For every $`n\ge1`$, writing $`\lambda=\vartheta(G,w)`$ and
$`\eta=\min_i w_i/\lambda`$, we have
```math
 \lambda^n\le\vartheta^+(G^{\vee n},w^{\otimes n})
       \le(q+1)2^{\lceil q\log(1+1/\eta)\rceil}\lambda^n.
                                                               \tag{8}
```
Indeed a tensor power of a Lovász optimizer is still primal
feasible on this disjunctive power. For the upper bound take
a Lovász dual optimizer $`Y`$ on $`G`$. Apply (2) to the
complement graph with $`B=Y/\lambda`$ and $`P=rr^\top/\lambda`$.
The resulting correlations are nonnegative and vanish on
distinct nonadjacent pairs of $`G^{\vee n}`$, since its
complement is $`(\overline G)^n`$. Multiplying by the upper
bound in (8) therefore gives feasible dual matrices.

Here too the limiting ratios can be far from one. For
vertex-transitive $`G`$ the [complement identities](../references.md#schrijver-numbers)
give
```math
 \vartheta(G)\vartheta(\overline G)
    =\vartheta'(G)\vartheta^+(\overline G)=q .
```
Indeed in either case a feasible dual on the complement,
divided by its common diagonal and then by $`q`$, gives a
feasible primal here with objective at least $`q`$ divided
by that diagonal. Conversely, average a primal optimizer
over automorphisms. It has constant diagonal $`1/q`$ and
constant row sum equal to its objective divided by $`q`$.
Multiplying by $`q^2`$ divided by its objective gives the
required dual on the complement. Thus the earlier examples
give ratios $`\vartheta^+((\overline G)^{\vee n})/
\vartheta(\overline G)^n`$ with arbitrarily large limits.

# Geometric rank under concentration around one word

One possible
way to upper bound the independence number is to construct tensors
that restrict to a nonzero diagonal tensor on every independent
set. A single length can admit more supports than the test on [all tensor powers](tensor-rank.md). We show
that for $`C_7`$, even without the restriction test, certain
supports still force an exponential base of at least $`7/2`$ for
geometric rank.

Specifically, suppose that for each nonzero entry on $`k`$ words of
length $`n`$ there exists a word confusable with every one of them,
at total Hamming distance $`o(nk)`$ from them, uniformly over entries.
Assume the whole diagonal is nonzero. The orders $`k\ge2`$ may
grow arbitrarily with $`n`$, and no factorization is required.
This covers, for example, the [supports witnessing the sharp test
length](tensor-rank.md#recognizing-the-support-condition) as
$`k\to\infty`$. The result is a limitation of this rank method.
It leaves the capacity open.

Use the [fitting minrank $`H_K(G)`$ and geometric rank $`\operatorname{GR}`$](tensor-rank.md)
over an algebraically closed field $`K`$ of arbitrary characteristic.
Write $`i\sim j`$ for equality or adjacency. For tensors over a
subfield use its algebraic closure as $`K`$. Logarithms are natural.

## A frequently occurring center

**Lemma.** Fix an integer $`m\ge1`$. Let $`T`$ be a tensor of order $`k\ge2`$ on a graph $`G`$ with
$`N\ge1`$ vertices, nonzero on the whole diagonal. Suppose every nonzero
entry has a label $`z`$ occurring at least $`m+1`$ times with every
label in the entry satisfying $`i\sim z`$. Assume $`0\le t=k-1-m<m`$.
Then
```math
 H_K(G)\le
  \left(1+\frac{2\log(2/(1-t/m))}{1-t/m}\right)
  \operatorname{GR}(T).
 \tag{1}
```
In particular $`t/m\le1/2`$ gives the absolute upper factor $`1+4\log4`$.

**Proof.** Write $`g=\operatorname{GR}(T)`$. Introduce independent
indeterminates $`u_{jz}`$ for $`2\le j\le k`$, $`z\in V(G)`$, and set
$`x_j(z)=u_{jz}y_z`$. Work temporarily over $`E=\overline{K(u)}`$.
The common zero set of $`T(e_i,x_2,\ldots,x_k)`$ in $`E^N`$ has
codimension at most $`g`$. Indeed extension of algebraically closed
fields preserves dimension. The substituted equations intersect the
original zero set with a linear subspace through the origin, which
meets a largest component since the equations are homogeneous.
Each linear cut decreases the dimension by at most one. Choose a
largest irreducible component $`W`$, a cone, and let its codimension
be $`\ell\le g`$. If $`\ell=N`$ the bound is immediate.

Write $`y^{[m]}=(y_z^m)_z`$. Group the terms by their unique center
$`z`$ and divide out $`y_z^m`$, possible since at least $`m`$ copies
occur among the input legs. This gives on $`W`$
```math
    L(y)y^{[m]}=0,\qquad
    L_{iz}(y)=0\quad(i\not\sim z).
 \tag{2}
```
The entries of $`L`$ are homogeneous of degree $`t`$ in $`y`$.
Every variable in column $`z`$ has label adjacent or equal to $`z`$.
The dependence on $`u`$ remains multiaffine, and
```math
  \left(\prod_{j=2}^k \partial_{u_{jz}}\right)L_{zz}
      =T(z,\ldots,z)y_z^t .
 \tag{3}
```

### Fitting matrices at a generic point

Let $`r`$ be the generic rank of $`L`$ on $`W`$. We first show
$`H_K(G)\le r+\ell`$. At a generic point $`y`$ of $`W`$, take
$`I=\{z:L_{zz}\ne0\}`$, $`J=V(G)\setminus I`$. Then $`L[I,I]`$
fits $`G[I]`$, with rank at most $`r`$.

For $`z\in J`$ there is a polynomial $`P_z`$ in all variables
$`(u,y)`$ vanishing at this generic point, involving only labels
adjacent or equal to $`z`$, whose gradient in the variables of label
$`z`$ is nonzero there. If $`y_z=0`$, take $`P_z=y_z`$. Otherwise,
by (3) take a shortest sequence of differentiations in the variables
$`u_{jz}`$ with nonvanishing result at the point, starting at
$`L_{zz}`$. Take $`P_z`$ to be the result just before the last
differentiation.

The gradients of all these polynomials in all $`kN`$ variables
span a space of dimension at most $`\ell`$. In fact the field
$`F=K(u,y)`$ has transcendence degree $`kN-\ell`$ over $`K`$, since
$`E`$ is algebraic over $`K(u)`$. The differentials of the variables
span $`\Omega_{F/K}`$, of dimension $`kN-\ell`$ since $`K`$ is
perfect. See the [generic-point calculation](../references.md#mixed-degrees-and-differentials).
Each gradient gives a relation among those differentials.
Keep only columns labeled by $`J`$, and for each $`z\in J`$ combine
the columns of label $`z`$ into a single column having nonzero
$`z`$-entry, possible by construction. This gives a fitting matrix
on $`J`$ of rank at most $`\ell`$. A block diagonal sum fits $`G`$.
Fitting matrices of bounded rank existing over an extension also
exist over $`K`$ by the Nullstellensatz, imposing the vanishing
minors and adjoining reciprocals of the diagonal entries. This
proves the claimed estimate.

### Bounding the generic rank by mixed degrees

It remains to bound $`r`$ in terms of $`\ell`$. We use mixed
degrees $`\deg_{a,b}`$ for cycles of dimension $`a+b`$ in a product
of two projective spaces. The indices count general hyperplanes in
the two factors. Equivalently they are the coefficients of the
top-degree part of the Hilbert polynomial multiplied by $`a!b!`$, by
[D’Andrea, Krick and Sombra, Proposition 1.8, Definition 1.9 and Corollary 1.14](../references.md#mixed-degrees-and-differentials).
In particular these degrees are nonnegative on effective cycles and vanish if
either index exceeds the dimension of its ambient factor.

Put $`Y=\mathbb P W`$, $`d=\dim Y=N-1-\ell`$. Let
$`\Gamma\subseteq \mathbb P^{N-1}\times\mathbb P^{N-1}`$
be the graph over $`Y`$ of the morphism
$`[y]\mapsto[y^{[m]}]`$. Then
```math
    \deg_{a,d-a}\Gamma=m^{d-a}\deg Y.                       \tag{4}
```
Indeed for $`h\ge N(m-1)`$, every monomial of degree $`h+mb`$
is a product of a degree-$`h`$ monomial and $`b`$ powers $`y_z^m`$.
Thus in bidegree $`(h,b)`$ the graph has Hilbert function that
of $`Y`$ in degree $`h+mb`$, proving (4) in all characteristics.

By (2), $`r<N`$ since $`y\ne0`$ generically on $`W`$. The case $`r=0`$ is immediate. Fix a nonzero generic $`r`$-minor, numbering the
corresponding columns last. Project the second factor of $`\Gamma`$
to its first $`N-r`$ coordinates, and call the closure of the
image $`\Gamma'`$. This rational projection is defined and
one-to-one with rational inverse on the dense open subset where
the minor is invertible. Indeed the first $`N-r`$ coordinates of
$`y^{[m]}`$ determine the rest by (2), and cannot all vanish.
The mixed degrees of $`\Gamma'`$ are thus at most those of
$`\Gamma`$ by [Proposition 1.16](../references.md#mixed-degrees-and-differentials).

Let $`X`$ in the original product be the cone in the second
factor over $`\Gamma'`$, obtained by adjoining the last $`r`$
second-factor variables freely to its bihomogeneous coordinate
ring. This is irreducible of dimension $`d+r`$. Setting these
variables successively to zero cuts the cone properly, with
multiplicity one at each step since each remaining ring is a
polynomial ring over the domain of $`\Gamma'`$. By
[Theorem 1.11](../references.md#mixed-degrees-and-differentials) we get
```math
 \deg_{a,d+r-a}X=\deg_{a,d-a}\Gamma'\le m^{d-a}\deg Y
       \qquad(0\le a\le d).                               \tag{5}
```
For $`a<r-\ell`$ the left side vanishes because $`d+r-a>N-1`$.
For $`a>d`$ it vanishes since $`X`$ projects into $`Y`$.

Over the dense open subset where the minor is invertible, the fiber
of $`X`$ over $`[y]`$ is a projective $`r`$-plane with the first
$`N-r`$ coordinates of $`[v]`$ proportional to those of
$`[y^{[m]}]`$, allowing the zero multiple. The $`r`$ chosen row
equations of $`L(y)v=0`$ have bidegree $`(t,1)`$. They cut these
fibers by $`r`$ independent linear equations down to the unique
point $`[y^{[m]}]`$. After each equation keep the closure of the
part over this open subset. This is an irreducible component since
the remaining fibers form a projective bundle there, by solving in
the invertible minor. The next equation cuts this component properly.
The final component is $`\Gamma`$. Repeated multiprojective Bézout
[Theorem 1.11](../references.md#mixed-degrees-and-differentials), dropping any other effective components, yields
```math
 m^d\deg Y=\deg_{0,d}\Gamma
 \le \sum_{j=0}^r\binom rj t^j\deg_{j,d+r-j}X .
```
By (5), with $`u_0=t/m`$,
```math
 1\le \sum_{j\ge r-\ell}\binom rj u_0^j
    \le \lambda^\ell(u_0+1/\lambda)^r
    \le \lambda^\ell \exp\bigl(-(1-u_0)r/2\bigr),
 \qquad \lambda=2/(1-u_0).
```
The sum ranges over $`0\le j\le r`$ and $`0^0=1`$ here. Therefore
$`r\le 2\ell\log(2/(1-u_0))/(1-u_0)`$. Combining the estimates
proves (1).

## A bound on powers of the seven-cycle

Let $`G`$ be a graph with $`s\ge2`$ vertices admitting a homomorphism
to $`C_5`$, and $`A`$ a nonempty subset of $`V(G)^n`$. Take a
tensor $`T`$ of order $`k\ge2`$ on $`A`$, with nonzero diagonal.
Fix $`B\ge0`$. Assume that for each nonzero entry $`T(x_1,\ldots,x_k)`$ there
exists a word $`c\in V(G)^n`$ such that
```math
         x_j\sim c\quad(1\le j\le k),\qquad
         \sum_{j=1}^k d_H(x_j,c)\le B .
```
Here $`\sim`$ denotes confusability in the strong power and $`d_H`$
is Hamming distance. The center $`c`$ need not be in $`A`$.

Put $`h=\lfloor3B/k\rfloor`$ and
$`V_u(a)=\sum_{j=0}^{\min(n,a)}\binom nj u^j`$.
For each coordinate $`i`$ take weights $`0\le y_{i,v}\le1`$ with
$`y_{i,v}+y_{i,v'}\le1`$ at adjacent vertices $`v,v'`$ of $`G`$.
Write $`w(x)=\prod_i y_{i,x_i}`$. We claim
```math
 \operatorname{GR}(T)\ \ge\
 \frac{\sum_{x\in A}w(x)}
      {(1+4\log4)\,V_{s-1}(2h)V_s(h)}.                       \tag{6}
```

Greedily choose $`S\subseteq A`$ by taking a remaining word of
maximum weight and deleting from consideration all words within
distance $`2h`$ of it. Each step deletes at most $`V_{s-1}(2h)`$
words of weight at most that of the word selected. Hence the words
in $`S`$ have mutual distances greater than $`2h`$, and
```math
     \sum_{x\in S}w(x)\ge
     \frac{\sum_{x\in A}w(x)}{V_{s-1}(2h)} .
```
At a nonzero entry of $`T|_{S^k}`$, more than $`2k/3`$ of the
words lie within distance $`h`$ of the center, since
$`h+1>3B/k`$. All of these are the same word $`z\in S`$. Every
other word has at most $`h`$ positions nonconfusable with $`z`$,
as it is confusable with the center in each position.

Let $`G_h`$ on $`S`$ join distinct words with at most $`h`$
nonconfusable positions. Apply (1) to $`T|_{S^k}`$ and $`G_h`$,
with $`m=\lfloor2k/3\rfloor`$ and $`t=k-1-m`$. Then
$`t/m\le1/2`$. Restriction does not increase geometric rank, so
$`H_K(G_h)\le(1+4\log4)\operatorname{GR}(T)`$.

For a matrix fitting $`G_h`$, multiply it entrywise by
```math
 P_{xy}=\sum_{j=0}^{\min(n,h)}(-1)^j
    \sum_{\substack{D\subseteq[n]\\|D|=j}}
          \prod_{i\in D}\mathbf 1_{x_i\not\sim y_i}.
```
On pairs with at most $`h`$ nonconfusable positions this mask is
one if there are none and zero otherwise, by the binomial theorem
over any field. Its rank is at most $`V_s(h)`$, since each
summand for $`D`$ has at most $`s^{|D|}`$ distinct rows.
Entrywise multiplication increases rank by at most this factor,
by expanding rank-one decompositions. The resulting matrix fits
$`G^{\boxtimes n}[S]`$, so has rank at least $`\sum_{x\in S}w(x)`$
by [the weighted minrank bound](tensor-rank.md#homomorphisms-to-the-pentagon).
This proves (6).

## Consequences

For $`A=V(G)^n`$ choose weights summing in each coordinate to
the [fractional clique cover number](schatten.md#transfer-to-graphs-mapping-to-the-pentagon)
$`\bar\chi_f(G)`$. If $`B=o(nk)`$, then $`h=o(n)`$, and both
volume factors in (6) are $`\exp(o(n))`$ by
$`\binom nj\le(en/j)^j`$ for $`j\ge1`$. Thus even the lower limit
of the $`n`$th roots is at least $`\bar\chi_f(G)`$. In particular,
on $`C_7`$ use weights $`1/2`$ for $`7/2`$.

If $`B=o(n)`$, the rate on all words is in fact $`s`$. Choose
a set of mutual distances greater than $`B`$ by greedy deletion,
with size at least $`s^n/V_{s-1}(\lfloor B\rfloor)`$. The triangle
inequality through $`c`$ implies that the restriction is diagonal.
Its geometric rank equals its size. The trivial upper bound $`s^n`$
gives the claim. This applies in particular to bounded orders
under the assumption $`B=o(nk)`$.

When $`k\to\infty`$, the base $`\bar\chi_f(G)`$ is optimal for
the class with $`B=o(nk)`$. Use a fitting matrix on
the power from a [clique partition](tensor-rank.md#homomorphisms-to-the-pentagon)
and lift it to a tensor by requiring $`x_2=\cdots=x_k`$ and taking
the matrix entry at $`x_1,x_2`$. This gives a nonzero diagonal and
$`B=n=o(nk)`$, with center $`x_2`$. A rank factorization bounds
the slice rank by the matrix rank, whose $`n`$th root tends to
$`\bar\chi_f(G)`$. Since geometric rank bounds partition and
slice rank from below, all three optimal rates agree. This
example also satisfies the all-powers diagonal restriction.

For a product $`T=T_1\otimes\cdots\otimes T_n`$ of order-$`k`$
tensors on $`C_7`$ with nonzero diagonal, suppose that every supported entry at
position $`i`$ has a letter confusable with all its labels and
different from at most $`b_i`$ of them. Take $`B=\sum_i b_i`$
in (6). The [sharpness family](tensor-rank.md#recognizing-the-support-condition)
allows $`b_i=2`$. A witness translated or reflected from
$`0,2,1,\ldots,1`$ uses the corresponding image of 1 as center.
Hence (6) gives a lower bound of $`7/2`$ on the exponential rate
when $`k\to\infty`$, including at $`n=\binom k2-1`$ where the
single-product test still holds. Individual examples can have
strictly larger rates.

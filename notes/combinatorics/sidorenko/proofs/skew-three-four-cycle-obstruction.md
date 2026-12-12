# A counterexample to the fifth-power four-cycle comparison

For the five-rung graph $`H_0`$ write
$`c(W)=t(C_4,W)`$. Use row and column indices modulo five
with differences $`0,\pm1`$ for the incidences.

**Theorem.** There is a symmetric nonnegative rational matrix $`V`$
of order $`2^{4038}`$, under the uniform law with every degree one,
such that

```math
1<t(H,V)<c(V)^5 .
 \tag{1}
```

Consequently the stronger comparison $`t(H,V)\ge c(V)^5`$ fails,
as does the lower bound by the fifth power of the Perron root of
the rung transfer. The ratio $`t(H,V)/c(V)^5`$ has infimum zero
by tensor powers. This does **not** give a Sidorenko counterexample.

We use the [affine realization](affine-sign-realization.md).
The sign choice below uses a partial matching of three labels.
We derive its four-cycle and ladder values directly.

## A finite kernel

Let $`q=2^{224}`$, and write $`K_\xi(X,Y)`$ for the two
characteristic-two kernels of equation (2) of the affine realization.
Thus $`X,Y`$ are uniform on the respective sets of size $`2q^3`$,
and the kernels have degrees one and values $`0,2q`$.

Use the skew matrix

```math
A=\begin{pmatrix}
 0&1&-1\\
 -1&0&1\\
 1&-1&0
 \end{pmatrix}.
```

Sample a matching $`P`$ by choosing an ordered pair $`i\ne j`$
uniformly in $`\{1,2,3\}`$ and an independent fair sign $`\epsilon`$.
With $`k`$ the remaining index, put $`P(i,j)=A_{ij}`$,
$`P(k,k)=\epsilon`$, and all other entries zero.
Our rectangular matrix is

```math
W_q((X_1,X_2,X_3),(Y_1,Y_2,Y_3))
   =\mathbb E_P K_{A_{ij}}(X_i,Y_j)K_\epsilon(X_k,Y_k).
 \tag{2}
```

It is nonnegative and rational. Its degrees equal one, by integrating
the two distinct variables on either side of each matching.

For either source $`H`$ or $`C_4`$ expand (2) independently at the
incidences. Each vertex has three labeled copies. For a fixed choice
of matchings, these copies carry a graph of signed incidences, two
above each original incidence. Its maximum degree is at most three.
Two point copies of the same point cannot share a neighbor. Copies
of distinct points have at most one common face copy above each
original common face, so have codegree at most two. Thus the affine
theorem applies. Every four-cycle of copies projects to a four-cycle
of the original graph.

Up to absolute error at most $`2^{-58}`$, the density of either source
is therefore the expectation over the matchings of

```math
\prod_L \left(1+\prod_{e\in L}\operatorname{sign}(e)\right),
 \tag{3}
```

where $`L`$ runs through all four-cycles of copies. We justify the
numerical error bound below.

## The square average

In an original square call the two diagonal matchings $`P,P'`$.
Above this square two distinct lifted four-cycles are disjoint,
since the matchings determine the continuation from any copy.
In expanding (3), every term that uses two such cycles above the
same square has expectation zero over either off-diagonal matching.
It uses both of its entries, including the independent fair sign.
In $`H`$ the off-diagonal incidences occur on no other square.
For $`C_4`$ the same statement holds trivially.

Write $`M=\mathbb E P=A/6`$. Averaging the two off-diagonal
matchings of a square thus gives $`1+B(P,P')`$, where

```math
B(P,P')=\sum_{u,v,u',v'}P(u,v)P'(u',v')
                                M(u,v')M(u',v).
```

View $`B`$ as an operator on the probability law of $`P`$.
Let $`J`$ be the constant projection there.
The five original squares are precisely those on consecutive
indices, sharing the diagonal matchings at each rung.
Consequently the averages of (3) for $`C_4,H`$ respectively are

```math
c_0=1+\langle1,B1\rangle,\qquad h_0=\operatorname{tr}(J+B)^5.
 \tag{4}
```

## A negative eigenvalue

Use the Frobenius inner product on real three-by-three matrices.
Let $`\Lambda f=\mathbb E[P f(P)]`$ and $`F(X)=M X^{\mathsf T}M`$.
Then $`B=\Lambda^* F\Lambda`$, and

```math
(B1)(P)=\langle P,MM^{\mathsf T}M\rangle
        =1/72=:\tau ,
```

since $`AA^{\mathsf T}A=3A`$ and $`\langle P,A\rangle=1`$.

Write $`\Delta X`$ for the diagonal part of $`X`$. The off-diagonal
entry of the matching is uniformly placed on the six possible sites,
the diagonal on three, and their product has expectation zero at
each pair of sites. Hence
$`\Lambda\Lambda^*X=(X+\Delta X)/6`$.
The nonzero eigenvalues of $`B`$, with multiplicities, are those of

```math
F\Lambda\Lambda^* X=\frac1{216}A(X+\Delta X)^{\mathsf T}A.
```

Its image is contained in the four-dimensional space
$`\mathcal V=\{X:X=\Pi X\Pi\}`$ for
$`\Pi=I-\mathbf1\mathbf1^{\mathsf T}/3`$.
On this space $`A X^{\mathsf T}A=3(X-\operatorname{tr}(X)\Pi)`$,
as is seen in an orthonormal basis of the two-dimensional plane
where $`A`$ is $`\sqrt3`$ times a quarter turn.

In units of $`1/216`$ the eigenvalues on $`\mathcal V`$ are

* $`3`$ on $`A`$, since its diagonal and trace vanish,
* $`-5`$ on $`\Pi`$, since $`\Pi(\Delta\Pi)\Pi=2\Pi/3`$,
* $`4`$ on $`X=\Pi\operatorname{diag}(z)\Pi`$ for $`\sum z_i=0`$.
  Here $`\Delta X=\operatorname{diag}(z)/3`$, so this is a
  two-dimensional traceless space and $`\Pi(\Delta X)\Pi=X/3`$.

These exhaust the space. The eigenvalue $`3/216=\tau`$ of $`B`$
belongs to the constant vector. Thus (4) gives

```math
c_0=1+\tau,\qquad
 h_0=(1+\tau)^5+\frac{2\cdot4^5-5^5}{216^5}
     =c_0^5-\frac{1077}{216^5}.
 \tag{5}
```

## Explicit approximation and consequences

For clarity, the error estimate used for (3) follows from the proof
of the affine theorem with the following crude counts. The graph on
copies has at most 15 points, 15 faces and 30 incidences.
There are at most 15 four-cycles since above each of the five original
squares there are at most three disjoint lifts. Thus (3) is at most
$`2^{15}`$. The probability of a coincidence among point $`v_i`$'s
or a forbidden nonempty slope sum at a point in that proof is at most
$`(105+15\cdot2^{14})/q<2^{18}/q`$.
On distinct $`v_i`$'s the absolute Fourier count is at most
$`2^{30+15}`$, including the bit patterns and the two choices per
face. For collisions of $`v_i`$'s there are at most $`15^{30}`$
partitions into groups and blocks, since each of the two partitions
can be specified by assigning a representative to each point.
For each such partition equation (4) of the affine proof bounds the
expected absolute count restricted to that partition by
$`2^{30+15}/q`$, including the bit and face choices.
The error for each fixed matching assignment is therefore at most

```math
\frac{2^{18}(2^{15}+2^{45})+15^{30}2^{45}}q
 <\frac{2^{166}}q=2^{-58}.
```

The same estimate holds after averaging.

Both $`c_0`$ and $`c(W_q)`$ are less than two. Since
$`1077/216^5>2^{-30}`$, (5) implies

```math
t(H,W_q)< c(W_q)^5-2^{-31},
```

using a total rounding allowance $`81\cdot2^{-58}`$.
Also $`t(H,W_q)>1`$ directly from (5).

For row triples $`x`$ and column triples $`y`$ use the symmetric
kernel

```math
V((x,y),(x',y'))=W_q(x,y')W_q(x',y).
```

Its order is $`(2q^3)^6=2^{4038}`$ and its degrees are one.
Since both sources are invariant under exchanging their sides,
their densities are the squares of the corresponding rectangular
densities. This proves (1).

Finally, let $`R`$ be the ordinary rung transfer for $`V`$ with
kernel $`V(a,d)V(c,b)`$ between $`(a,b)`$ and $`(c,d)`$ on the
probability law with density $`V`$. Its largest eigenvalue
$`\rho`$ satisfies $`\rho\ge\langle1,R1\rangle=c(V)`$.
The fifth trace equals $`t(H,V)`$, so this example gives

```math
\operatorname{tr}R^5<\rho^5,\qquad
 \rho\operatorname{tr}R^5<\rho^6\le\operatorname{tr}R^6 .
```

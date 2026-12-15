# A bound with exponent sixteen

Let $`H=H_0`$. Write its rows as
$`0,1,2,3,4`$ and columns as $`5,6,7,8,9`$, joining row $`i`$
to column $`j`$ if $`j-i`$ is $`0,1`$ or $`-1`$ modulo five.
Its bipartite complement is a ten-cycle.

**Theorem.** For any nonnegative measurable kernel $`G`$ on a
product of probability spaces with laws $`\mu,\nu`$ and finite
third moment,

```math
t(C_4,G)^{11/2}
   \le (\mathbb E G^{7/6})^6\,t(H,G),
 \qquad
 \|G^{15/16}\|_{L^{16/11}(\nu)\to L^{16/5}(\mu)}^{16}
   \le t(H,G).
\qquad\text{(1)}
```

The power of the operator kernel is pointwise. For $`0\le G\le1`$
testing the operator with constants gives

```math
t(H,G)\ge(\mathbb E G)^{16}.
```

This improves the exponent $`33/2`$ of the
[earlier estimate](square-extension.md). The target exponent
$`15`$ remains open.

## A symmetric square and two extensions

Work first on one finite space with a positive reference probability
law. Write $`D(S)`$ for relative entropy of a tuple $`S`$ against
the product reference law and use concatenation for tuples. Thus
$`D(U\mid V)=D(UV)-D(V)`$ is expected conditional relative entropy.
It increases under additional conditioning since the difference is
a conditional mutual information. Sampling from a prescribed
conditional law given some previously drawn variables, using fresh
randomness, adds just that conditional relative entropy to the total
provided the conditioning tuple has the prescribed law.

Start with a law on the square $`X,A;Y,Z`$, invariant under
separate row and column swaps and under transposition
$`(X,Y)(A,Z)`$. Assume the rows are independent given the columns
and conversely. Denote the common symmetric edge law by $`\pi`$,
and write

```math
R=D(XAYZ),\quad m=D(XA)=D(YZ),\quad
 r=D(XY),\quad a=D(X),\quad \gamma=(R-m)/2 .
```

Thus $`D(A\mid YZ)=D(Z\mid XA)=\gamma`$ and
$`D(XAY)=(R+m)/2`$.

Given this square, independently draw $`B`$ from the law of $`A`$
given $`Y,Z`$, and $`(C,P)`$ from the law of $`(A,Z)`$ given
$`X,Y`$. We will use three symmetries of this source law.

* The full law is invariant under exchanging $`A`$ and $`B`$.
* On $`X,A,C,Y,Z,P`$, one may exchange the two pairs $`(A,Z)`$
  and $`(C,P)`$, since these are conditionally iid given $`X,Y`$.
* On these same six variables one may transpose via
  $`(X,Y)(A,Z)(C,P)`$, by the square symmetry.

Every edge of either square, as well as $`BY,BZ`$, has law $`\pi`$.
Use the following entropies.

```math
\begin{aligned}
 T&=D(XACYZP)=2R-r,&
 z&=D(XACZP)=D(ACYZP),\\
 w&=D(Y\mid XAC)=D(X\mid YZP),&
 s&=D(ACZP),\\
 u&=D(XCZP)=D(ACYP),&
 J&=D(ABCP),\\
 F&=D(ABCYP),&
 F'&=D(ABCZP).
 \end{aligned}
```

Also $`D(XAYZP)=D(XACYP)=T-\gamma`$. For example, the first
omits $`C`$, whose conditional relative entropy given the other
five variables is $`D(C\mid XYP)=\gamma`$. The second omits $`Z`$
and uses $`D(Z\mid XAY)=\gamma`$.

**First construction.** Start with the values of vertices
$`(0,1,3,6,8)`$ distributed as $`(B,A,C,Z,P)`$. Draw vertex $`5`$
as another $`Z`$ given $`(A,B,C,P)`$. These six vertices have cost
$`2F'-J`$. Now extend twice using the following rule on four
vertices with law $`(A,C,Z,P)`$. First draw a new $`Y`$ given
$`(A,C,Z,P)`$, then a new $`X`$ given just $`(Y,Z,P)`$.
The cost is $`z-s+w`$.

* Apply this to $`(1,3,6,8)`$, putting the new values at $`(7,2)`$.
* Apply it to $`(0,3,5,8)`$, putting the new values at $`(9,4)`$.

The second input has the stated law by the sampling of vertex $`5`$
and the interchange of $`A,B`$. The initial six vertices give the
four edges between $`0,1`$ and $`5,6`$, and the edge $`3,8`$.
The first extension joins $`7`$ to $`1,3`$ and $`2`$ to $`7,6,8`$.
The second joins $`9`$ to $`0,3`$ and $`4`$ to $`9,5,8`$.
Hence all edges of $`H`$ have law $`\pi`$, at total cost

```math
K_1=2F'-J+2(z-s+w).
\qquad\text{(2)}
```

**Second construction.** Start with $`(0,2,5,6,7)`$ distributed
as $`(A,X,Z,Y,P)`$, at cost $`T-\gamma`$. For each line of
the table, use the indicated conditional law with the listed
vertices in order.

```math
\begin{array}{c|c|c|c}
 \text{new vertex}&\text{input vertices}&
 \text{conditional law}&\text{cost}\\ \hline
 8&(5,7,0,2)& B\mid C,A,P,Y & F-u\\
 3&(0,8,7,5)& Y\mid P,B,A,C & F-J\\
 9&(5,8,0,3)& X\mid C,B,P,Y & T-\gamma-u\\
 4&(9,5,8)& Y\mid X,C,B & w\\
 1&(6,5,7)& X\mid Y,Z,P & w
\end{array}
```

For the first line the input $`(Z,P,A,X)`$ has the law of
$`(A,C,Z,Y)`$ by transposition and then of $`(C,A,P,Y)`$
by exchanging the pairs. The next three lines take their inputs as
marginals of the preceding sampling step together with its input.
The costs for $`9,4`$ use the interchange of $`A,B`$. The last
input is from the initial five vertices. Initially both $`0,2`$
are joined to $`6`$, and $`0,2`$ are joined to $`5,7`$, respectively.
The five lines supply the required edges from $`8`$ to $`2`$,
from $`3`$ to $`8,7`$, from $`9`$ to $`0,3`$, from $`4`$ to
$`9,5,8`$, and from $`1`$ to $`6,5,7`$. Thus all edges again
have law $`\pi`$, at cost

```math
K_2=2(T-\gamma)+2F-J-2u+2w.
\qquad\text{(3)}
```

**Averaging.** Since conditioning increases conditional relative
entropy,

```math
\begin{aligned}
 F+F'-J &\le D(ABCYZP)
       \le z+D(B\mid XACYZP)=z+\gamma,\\
 z+w &\le T,\\
 u &\ge D(XCP)+D(Z\mid X)=(R+m)/2+r-a,\\
 s &\ge D(AZ)+D(CP)=2r .
 \end{aligned}
```

As $`m\ge2a`$, the better of the two constructions has cost

```math
\begin{aligned}
 K&\le (K_1+K_2)/2\\
   &= F+F'-J+z+T-\gamma-s-u+2w\\
   &\le 3T-s-u\le \tfrac{11}2R-6r.
 \end{aligned}
\qquad\text{(4)}
```

## Densities

For a symmetric positive kernel $`L`$ on the finite space write
$`j=\mathbb E_\pi\log L`$. Jensen applied to the constructed law
gives

```math
\log t(H,L)\ge15j-K\ge15j-\tfrac{11}2R+6r .
\qquad\text{(5)}
```

Taking the square law with density
$`L(X,Y)L(X,Z)L(A,Y)L(A,Z)/t(C_4,L)`$ satisfies all square
conditions. Then $`R=4j-\log t(C_4,L)`$ and
$`r\ge (7/6)j-\log\mathbb E L^{7/6}`$ by Jensen. Substitution
proves the first inequality of (1) for $`L`$.

For the second inequality fix any positive symmetric edge law
$`\pi`$. Among laws on the square with all four edge marginals
$`\pi`$, a minimizer of $`R`$ exists with $`R\le4r-4a`$.
Indeed sample $`X`$, then $`Y,Z`$ independently from the
conditional edge law given $`X`$, then $`A`$ as another $`X`$
given $`Y,Z`$. This feasible law has cost
$`2(2r-a)-D(YZ)\le4r-4a`$ and the feasible set is compact.
Strict convexity makes the minimizer unique, hence invariant under
the square symmetries. It has conditionally independent rows given
the columns, since resampling the rows independently with the same
conditional marginals preserves the four edge laws and removes the
corresponding conditional mutual information. The same holds with
sides reversed. Thus (5) gives

```math
\log t(H,L)\ge15j-16r+22a .
```

For any positive $`h`$ of $`L^{16/11}`$ norm one, take
$`\pi`$ with density $`L(X,Y)^{15/16}h(X)h(Y)/Z_0`$, where $`Z_0`$
normalizes it. Jensen gives
$`\mathbb E_\pi\log(h(X)h(Y))\le (22/16)a`$, so

```math
16\log Z_0\le15j+22a-16r\le\log t(H,L).
\qquad\text{(6)}
```

For a finite positive rectangular kernel $`G`$ take the reference law
$`\mu\otimes\nu`$ and symmetric kernel

```math
L((x,y),(u,v))=G(x,v)G(u,y).
```

Both graph densities for $`L`$ are the squares of those for $`G`$,
by separating the coordinates and using invariance of each graph
under exchange of its two sides. Likewise
$`\mathbb E L^{7/6}=(\mathbb E G^{7/6})^2`$. This proves the first
inequality for $`G`$. In (6) set $`h(x,y)=f(x)g(y)`$ for positive
$`f,g`$ of $`L^{16/11}`$ norm one. Then
$`Z_0=(\int G^{15/16} f g\,d\mu\,d\nu)^2`$.
Taking the supremum proves the second inequality by positivity and
duality.

Zero entries follow by continuity. For general probability spaces
use finite product partition approximations converging in $`L^3`$.
Both densities converge by telescoping and Hölder at each vertex.
The powers $`G^{15/16}`$ converge in $`L^{16/5}`$ by Hölder
continuity, and this norm of the kernel bounds the displayed
operator norm by Hölder. This proves (1).

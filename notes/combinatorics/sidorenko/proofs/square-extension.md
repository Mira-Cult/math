# Two laws for extending a square

Let $`H=H_0`$. Use independent row and
column variables with probability laws $`\mu,\nu`$ in the densities.

**Theorem.** For every nonnegative measurable rectangular kernel
$`G`$ with finite third moment,

```math
t(C_4,G)^{23/4}\le
     (\mathbb E G^{16/13})^{13/2}\,t(H,G),
\qquad\text{(1)}
```

```math
\big\|G^{10/11}\big\|_{L^{33/23}(\nu)\to L^{33/10}(\mu)}^{33/2}
 \le t(H,G).
\qquad\text{(2)}
```

The kernel power is pointwise. In particular, for $`0\le G\le1`$
and $`p=\mathbb E G`$,

```math
t(H,G)\ge p^{33/2}.
\qquad\text{(3)}
```

Indeed in (2) test with constants and use $`G^{10/11}\ge G`$.
This improves the exponent $`17`$ given by testing the
[previous power estimate](tilted-square.md) with constants.
The desired exponent $`15`$ remains open.

## Entropy notation and the labelled graph

First work on finite spaces with positive atom masses.
Write $`D(\cdot)`$ for relative entropy with respect to the reference
product of row and column laws. In particular,
$`D(U\mid V)=D(U,V)-D(V)`$ is expected conditional relative entropy.
We use natural logarithms and the chain rule

```math
I(U;Z\mid V)=D(U\mid V,Z)-D(U\mid V)\ge0
```

for conditional mutual information, with equality for conditional
independence.

Use the row labels $`X,A,B,C,X'`$ and column labels $`Y',P,Q,Z,Y`$
in these orders. We construct laws for the following graph.

```math
\begin{array}{c|c}
 \text{row}&\text{adjacent columns}\\\hline
 X&P,Q,Z,Y\\
 A&Q,Z,Y\\
 B&Y',Z,Y\\
 C&Y',P,Y\\
 X'&Y',P,Q
\end{array}
```

Deleting $`XY`$ gives $`H`$, since the omitted columns at row $`i`$
are then $`i`$ and $`i-1`$ modulo five.

Start with any law on the square $`X,A;Y,Z`$, invariant under
the two separate swaps of the rows and of the columns. Assume
that given either pair the other pair is conditionally independent.
All four edges have a common law $`\pi`$. Write

```math
\begin{gathered}
 R=D(X,A,Y,Z),\quad d=D(X,A),\quad h=D(Y,Z),\\
 r=D(X,Y),\quad a=D(X),\quad b=D(Y),\quad
 m=(d+h)/2,\quad l=a+b.
 \end{gathered}
```

Conditional independence gives

```math
D(A\mid Y,Z)=(R-h)/2,\qquad
 D(Y\mid X,A)=(R-d)/2 .
\qquad\text{(4)}
```

Our aim is to realize the displayed graph with edge laws $`\pi`$
and total relative entropy $`K`$ satisfying

```math
K\le 5R-\frac72 r-m-\frac12 l .
\qquad\text{(5)}
```

## Choosing the extra column

Given the square, draw $`B`$ from the conditional law of $`A`$
given $`Y,Z`$, using fresh randomness. Write

```math
\tau=I(B;Z\mid X,Y,A).
```

Since $`X,B;Y,Z`$ has the square law, by (4)

```math
I(B;Z\mid X,Y)=R+r-(R+d)/2-(R+h)/2=r-m.
```

By construction $`B,A`$ are conditionally independent given
$`X,Y,Z`$, so the chain rule gives

```math
I(B;A\mid X,Y)=r-m-\tau.
\qquad\text{(6)}
```

We choose between two conditional laws for $`Q`$,
using fresh randomness in each case.

* In the first law sample $`Q`$ from the conditional law of $`Y`$
  given $`X,A`$. This has cost $`(R-d)/2`$ by (4).
  Conditional on $`X,Y,A`$, the variables $`B,Q`$ are independent,
  so $`I(B;Q\mid X,Y)\le r-m-\tau`$ by (6).
  The triples $`X,Y,B`$ and $`X,Y,Q`$ have the corresponding
  square marginals. Thus

```math
\begin{aligned}
   D(B,Q\mid X,Y)
    &\le (R+d)/2-r+(R+h)/2-r+r-m-\tau\\
    &=R-r-\tau .
   \end{aligned}
\qquad\text{(7)}
```

  Certainly $`D(B,Q)\ge l`$.

* In the second law sample $`Q`$ from the conditional law of $`Z`$
  given $`X,Y,A,B`$ in the five-variable experiment.
  The cost is

```math
D(Z\mid X,Y,A,B)=D(Z\mid X,Y,A)+\tau=(R-d)/2+\tau
```

  by (4) and conditional independence of the square columns.
  Now $`X,B;Y,Q`$ has the square law, so

```math
D(B,Q)=r,\qquad D(B,Q\mid X,Y)=R-r .
\qquad\text{(8)}
```

In both cases $`X,A,Q`$ has the law of $`X,A,Y`$.

## Completing the graph

Conditional on $`X,Y`$, add $`C,P`$ from the square law of
$`A,Z`$ given $`X,Y`$, independently of everything else.
The cost is $`R-r`$. The relative entropy of these eight vertices
is now $`3R-r-m`$ in the first law and $`3R-r-m+\tau`$ in
the second. All required edges so far have law $`\pi`$.

Finally draw $`X',Y'`$ from the conditional law of $`X,Y`$
given $`B,C,P,Q`$, independently of the other variables once
these four are given. This realizes the five remaining edges
with the required marginals. By the conditional independence in
the preceding paragraph, the cost of this step is

```math
D(X,Y\mid B,C,P,Q)
 =R+D(B,Q\mid X,Y)-D(B,C,P,Q).
```

We have $`D(B,C,P,Q)\ge D(C,P)+D(B,Q)=r+D(B,Q)`$.
Thus (7) and (8) bound the cost by $`2R-2r-l-\tau`$
and $`2R-3r`$, respectively.

The better of the two laws gives

```math
K\le5R-4r-m+\min\{r-l-\tau,\tau\}.
```

The minimum is at most the average $`(r-l)/2`$. This proves (5).

## From the two laws to the bounds

For positive $`G`$, put $`J_G=\mathbb E_\pi\log G`$.
For the law obtained in (5), delete the extra edge $`XY`$ and
apply Jensen relative to the reference product measure. This gives

```math
\log t(H,G)\ge15J_G-K .
\qquad\text{(9)}
```

To prove (1), take the square law with density

```math
G(X,Y)G(X,Z)G(A,Y)G(A,Z)/t(C_4,G).
```

This law has the required symmetries and conditional independence,
and $`R=4J_G-\log t(C_4,G)`$. By conditioning,
$`(R+d)/2=D(X,A,Y)\ge2r-b`$ and likewise
$`(R+h)/2\ge2r-a`$. Also $`m\ge l`$.
Thus $`m+l\ge4r-R`$ and

```math
m+\tfrac12 l\ge\tfrac34(m+l)\ge\tfrac34(4r-R).
```

Substitute in (5) to get $`K\le(23/4)R-(13/2)r`$.
Applying Jensen on the edge law yields

```math
r\ge\tfrac{16}{13} J_G-\log\mathbb E G^{16/13},
```

which cancels the $`J_G`$ terms in (9) and proves (1).

For (2), fix an arbitrary strictly positive edge law $`\pi`$.
There is a square law with the required properties, these four
edge marginals, and $`R\le4r-2l`$. Indeed sample $`X`$ from its
marginal and draw $`Y,Z`$ independently given $`X`$ according
to $`\pi`$. Then add $`A`$ from the conditional law of $`X`$
given $`Y,Z`$, with fresh randomness. This gives all four
marginals at total cost

```math
2(2r-a)-D(Y,Z)\le4r-2l .
```

Now minimize total relative entropy over laws with the four
prescribed edge marginals. A minimizer exists by compactness and
is unique by strict convexity, hence invariant under both swaps.
It has conditionally independent rows given the columns since
resampling the rows independently with their given conditional
marginals preserves every edge law and removes the corresponding
conditional mutual information. The same holds with the sides
reversed. This proves the assertion.

Consequently (5) and $`m\ge l`$ give

```math
K\le \tfrac{33}2 r-\tfrac{23}2 l .
\qquad\text{(10)}
```

Let $`f,g`$ be positive row and column functions, respectively,
of $`L^{33/23}`$ norm one. Take $`\pi`$ with density proportional
to $`G^{10/11} f g`$, writing $`Z_0`$ for its normalizing integral.
Jensen at the two vertices gives
$`\mathbb E_\pi\log(fg)\le(23/33)l`$. Hence

```math
\log Z_0=\tfrac{10}{11}J_G+\mathbb E_\pi\log(fg)-r
 \le\tfrac{10}{11}J_G+\tfrac{23}{33}l-r
 \le\tfrac2{33}\log t(H,G)
```

by (9)–(10). Taking the supremum proves (2) by positivity
and duality.

On finite spaces zero entries follow by continuity.
For general probability spaces use finite product partition
approximants converging in $`L^3`$. Both graph densities converge
by telescoping and Hölder at each vertex. The powers $`G^{10/11}`$
converge in $`L^{33/10}`$ by Hölder continuity, and this kernel norm
bounds the operator norm in (2) by Hölder. This proves the theorem.

# A global bound from two squares sharing an edge

Let $`H=H_0`$, labelled with edges
$`a_i b_{i+j}`$ for $`i`$ modulo five and $`j=-1,0,1`$ after cyclic
relabelling. Its two sides have probability laws $`\mu,\nu`$,
respectively, with vertices independent in the density.

**Proposition.** For every nonnegative measurable rectangular kernel
$`G`$ with finite third moment,

```math
t(C_4,G)^6\le (\mathbb E G)^6(\mathbb E G^3)\,t(H,G).
\qquad\text{(1)}
```

This strengthens the [four-cycle bound](four-cycle-entropy.md) since
$`t(C_4,G)\le(\mathbb E G^2)^2\le(\mathbb E G)(\mathbb E G^3)`$
by the Schatten norm comparison and Cauchy–Schwarz.

It suffices to prove (1) for positive kernels on finite spaces with
full-support laws. Continuity allows zero entries, then finite product
partition approximation in $`L^3`$ gives the measurable statement by
telescoping and Hölder at each variable.

Use relative entropy $`D`$ with respect to the reference product laws
and write $`D(X\mid Z)=D(X,Z)-D(Z)`$ for expected conditional
relative entropy. Conditioning on more variables can only increase
this quantity by convexity. Use natural logarithms.

Sample $`(U,V,Y,Z)`$ with density

```math
\frac{G(U,Y)G(U,Z)G(V,Y)G(V,Z)}{t(C_4,G)}
```

relative to $`\mu^2\nu^2`$. Set

```math
\begin{gathered}
 R=D(U,V,Y,Z),\quad d=D(U,V),\quad h=D(Y,Z),\\
 b=D(Y),\qquad r=D(U,Y),\qquad J=\mathbb E\log G(U,Y).
 \end{gathered}
```

All four edges have the same law, and $`R=4J-\log t(C_4,G)`$.
The columns are conditionally independent and identically distributed
given the rows, and conversely. In particular

```math
D(U,V,Y)=(R+d)/2,\qquad D(U,Y,Z)=(R+h)/2,\qquad
 d+2b\ge4r-R .
\qquad\text{(2)}
```

The last inequality follows from $`D(U,V,Y)\ge2r-b`$ by conditioning.

Keep $`U,V`$ and draw three columns $`Y_0,Y_1,Y_2`$ independently
from the conditional column law given the rows. This tuple has
relative entropy $`d+3(R-d)/2`$. Every two of its columns together
with the rows have the original square law. Form a second copy
$`(U,V',Y_0,Y_3,Y_4)`$ sharing the edge $`(U,Y_0)`$, with the
two tuples conditionally independent given that edge. The joint
relative entropy is

```math
2\big(d+3(R-d)/2\big)-r=3R-d-r .
\qquad\text{(3)}
```

Use $`U,V,V'`$ for $`a_0,a_1,a_4`$, respectively, and $`Y_i`$
for $`b_i`$. Sample the remaining two rows independently conditional
on these eight vertices, using the conditional distribution of $`U`$
given $`Y_1,Y_2,Y_3`$ for $`a_2`$ and given $`Y_2,Y_3,Y_4`$
for $`a_3`$. Both conditional laws are computed in the experiment
of (3). Every required edge now has the square edge law. Indeed the
first three row assignments use edges of the two copies, and each
added row has the same joint law with its adjacent triple as $`U`$.

The relative entropy cost of $`a_2`$ satisfies

```math
\begin{aligned}
 D(U\mid Y_1,Y_2,Y_3)
 &=D(U\mid Y_1,Y_2)+D(Y_3\mid U,Y_1,Y_2)-D(Y_3\mid Y_1,Y_2)\\
 &\le (R-h)/2 + D(Y_3\mid U,Y_0)-b\\
 &= (R-h)/2+(R+h)/2-r-b
 =R-r-b .
 \end{aligned}
```

For the middle term in the first line, further condition on $`Y_0`$
and use conditional independence of the two copies given $`U,Y_0`$.
The other evaluations use (2). By symmetry the same cost bound holds
for $`a_3`$. Thus the full tuple has relative entropy

```math
K\le 3R-d-r+2(R-r-b)=5R-d-3r-2b\le6R-7r .
```

For a probability density $`Q`$ and a positive function $`F`$,
Jensen gives $`\log\int F\ge\int Q\log F-\int Q\log Q`$.
Apply this to the constructed tuple and the product over the fifteen
edges, then to the square edge law with $`G`$ and $`G^3`$:

```math
\begin{aligned}
 \log t(H,G)&\ge15J-K\ge6\log t(C_4,G)-9J+7r,\\
 r&\ge J-\log\mathbb E G,\qquad
 r\ge3J-\log\mathbb E G^3 .
 \end{aligned}
```

Use six copies of the first lower bound on $`r`$ and one of the
second. The terms in $`J`$ cancel and exponentiation proves (1).

# A global four-cycle bound for the five-rung graph

Let $`H=H_0`$ have edges $`a_i b_{i+j}`$
for $`i`$ modulo five and $`j=-1,0,1`$ after a cyclic relabelling.
The vertices on the two sides are sampled independently from
probability spaces with laws $`\mu,\nu`$, respectively.

**Proposition.** For every nonnegative rectangular kernel $`G`$
of positive finite third moment,

```math
t(C_4,G)^7\le (\mathbb E G)^7(\mathbb E G^3)^2\,t(H,G).
\qquad\text{(1)}
```

No regularity or normalization is assumed.

It suffices to prove this for positive kernels on finite spaces
with full-support laws. Continuity allows zero entries. Finite
product partitions approximating $`G`$ in $`L^3`$ then give the
measurable version by telescoping and Hölder at each variable,
since the maximum degrees are at most three.

For a random tuple $`Z`$, denote by $`D(Z)`$ its relative entropy
with respect to the product of the specified reference laws for
its coordinates. Write $`D(Z\mid V)=D(Z,V)-D(V)`$ for the expected
conditional relative entropy. Conditioning on more variables can
only increase this quantity, by convexity. In particular
$`D(Z_1,Z_2\mid V)\ge D(Z_1\mid V)+D(Z_2\mid V)`$, with equality
under conditional independence. All logarithms are natural.

Sample a square $`(U,V,Y,Z)`$ with density

```math
\frac{G(U,Y)G(U,Z)G(V,Y)G(V,Z)}{t(C_4,G)}
```

relative to $`\mu^2\nu^2`$. Set

```math
R=D(U,V,Y,Z),\quad d=D(U,V),\quad h=D(Y,Z),\quad
 r=D(U,Y),\quad J=\mathbb E\log G(U,Y).
```

By symmetry all four edges have the same law, and
$`R=4J-\log t(C_4,G)`$. Conditionally on $`U,V`$, the two columns
are independent and identically distributed, with
$`c=D(Y\mid U,V)=(R-d)/2`$. Therefore

```math
\frac{R+d}{2}=D(U,V,Y)\ge 2r-D(Y).
```

As $`h\ge2D(Y)`$, we have $`d+h\ge4r-R`$.

Keep $`U,V`$ and sample five columns independently from their
common conditional law given these two rows. Identify $`U,V`$
with two row vertices of $`H`$. For each remaining row vertex,
sample its value from the conditional law of $`U`$ given the
three columns adjacent to that vertex, independently of all other
rows given the five columns. Here the conditional law used for
sampling is computed in the original experiment with two rows
and five columns. Thus every edge of the resulting random tuple
has the square edge law. If $`Y_1,Y_2,Y_3`$ are any three distinct
column coordinates, the relative entropy $`K`$ of this tuple is

```math
K=d+5c+3e,\qquad e=D(U\mid Y_1,Y_2,Y_3).
```

The triple is exchangeable, with each pair having the square
column-pair law. Its relative entropy is at least $`3h/2`$.
Indeed in the chain rule the three conditional contributions
are nondecreasing, and the first two sum to $`h`$.
By row symmetry and the conditional entropy inequality,

```math
2e\le D(U,V\mid Y_1,Y_2,Y_3)\le d+3c-3h/2.
```

It follows that

```math
K\le \frac52d+\frac{19}2 c-\frac94 h
 =\frac{19}4 R-\frac94(d+h)\le7R-9r.
```

For any density $`Q`$ and positive function $`F`$ on a probability
space, Jensen gives $`\log\int F\ge\int Q\log F-\int Q\log Q`$.
Apply this first to the constructed tuple and the product over
the fifteen edges of $`H`$, then to the square edge law and
$`G,G^3`$. This gives

```math
\begin{aligned}
 \log t(H,G)
 &\ge 15J-K \ge 7\log t(C_4,G)-13J+9r,\\
 r&\ge J-\log\mathbb E G,\qquad
 r\ge3J-\log\mathbb E G^3 .
 \end{aligned}
```

Use seven copies of the first bound for $`r`$ and two of the
second. The terms in $`J`$ cancel, proving (1).

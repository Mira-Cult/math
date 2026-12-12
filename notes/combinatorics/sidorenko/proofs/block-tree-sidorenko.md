# A tree on a subset of one side

For the minimum-order question consider a finite simple bipartite graph $`H`$
with sides $`V,J`$. Partition $`V=U\sqcup Z`$ with $`u=|U|`$ and
$`k=|Z|\ge1`$. For $`j\in J`$ put

```math
R_j=N(j)\cap U,\quad B_j=N(j)\cap Z,\quad
 r_j=|R_j|,\quad b_j=|B_j|.
```

**Criterion.** Suppose a tree $`T`$ on $`Z`$ makes every nonempty $`B_j`$
connected, and

```math
\sum_{j:\,R_j=U} b_j\ge k.                   \tag{1}
```

Then $`H`$ is Sidorenko.

Three special cases illustrate the criterion.

* If each $`b_j`$ is $`0,1`$ or $`k`$, any tree works.
  It suffices to have at least $`k`$ opposite vertices with
  $`R_j=U`$ and $`b_j=1`$. There is no restriction on the distribution
  of these singleton incidences among the points of $`Z`$.
* The case $`k=2`$ gives the sufficient condition of two opposite
  vertices each missing one point of $`V`$. Take $`Z`$ to contain
  the missed points and pad to size two if necessary.
* For $`U=\varnothing`$ this recovers tree-arrangeability on $`V`$
  ([Kim, Lee and Lee, arXiv:1310.4383v3, (1.4) and Theorem 1.1](https://arxiv.org/pdf/1310.4383v3#page=4)).
  Here (1) can be dropped. The case $`k=1`$ with (1) recovers the
  universal-vertex theorem of
  [Conlon, Fox and Sudakov, arXiv:1004.4236v2, Theorem 1.2](https://arxiv.org/pdf/1004.4236v2#page=3).
  We make no priority claim.

## Conditional inequality

Use [Coregliano and Razborov, Theorem 3.1, arXiv:2108.06599v2](https://arxiv.org/pdf/2108.06599v2#page=9).
It suffices to treat bounded biregular bigraphons on probability
spaces $`(X,\mu),(Y,\nu)`$, with both degrees scaled to one. Zero
mean and edgeless graphs are immediate. Replace $`W`$ by
$`(1-\epsilon)W+\epsilon`$ and use bounded convergence at the end,
so $`W`$ is bounded away from zero throughout the proof.

Fix the variables $`x_U`$. For $`R\subseteq U`$ write

```math
W_R(y)=\prod_{i\in R}W(x_i,y),\quad
 D_R=\int W_R\,d\nu,\quad
 D_{R+x}=\int W_R(y)W(x,y)\,d\nu(y).
```

Give $`y_j`$ the probability law $`\nu_j=W_{R_j}\nu/D_{R_j}`$,
independently over $`j`$, and write $`h_j(x)=D_{R_j+x}/D_{R_j}`$.
Define

```math
L(x_U)=
 \int\prod_{j\in J}\prod_{i\in B_j} W(x_i,y_j)
      \,d\mu^Z(x_Z)\prod_{j\in J}d\nu_j(y_j).
```

The full homomorphism density is
$`t=\int L(x_U)\prod_j D_{R_j}\,d\mu^U(x_U)`$.
Under the tree hypothesis alone we claim

```math
L(x_U)\ge
   \left[\int\prod_{j\in J} h_j(x)^{b_j/k}\,d\mu(x)\right]^k .    \tag{2}
```

Indeed let $`\lambda`$ be a probability law on $`X`$ with density
$`f`$ relative to $`\mu`$, bounded above and away from zero. For
each $`i\in Z`$ use the star law with density

```math
f(x_i)\prod_{j:\,i\in B_j} \frac{W(x_i,y_j)}{h_j(x_i)}
```

relative to $`\mu`$ on $`x_i`$ and the product of the corresponding
$`\nu_j`$ on the incident variables. Each factor in the product has
conditional mean one given $`x_i`$. For adjacent $`i,i'`$ of the tree,
both star laws have the same marginal density $`p_{ii'}`$ on the
shared variables $`\{y_j:i,i'\in B_j\}`$. That density is

```math
\int\prod_{j:\,i,i'\in B_j}
              \frac{W(x,y_j)}{h_j(x)}\,d\lambda(x).
```

Glue these laws along the tree. Explicitly, divide the product of
all star densities by the product of $`p_{ii'}`$ over the tree edges.
The resulting function $`P`$ is a probability density relative to
the product law in $`L`$ with all prescribed star marginals.
To check this, remove any leaf $`i`$ with neighbor $`i'`$.
Connectedness of each $`B_j`$ means that every variable of the
leaf star shared with any other star is shared with $`i'`$.
Integrating over $`x_i`$ and the $`y_j`$ variables appearing only in the leaf star cancels the
denominator $`p_{ii'}`$. Repeating towards any chosen root leaves
exactly its star density. Unused variables are independent.
All factors and quotients are bounded above and away from zero.

Apply Jensen for the logarithm, integrating under $`P`$ and dividing
the integrand in $`L`$ by $`P`$. The factors $`W`$ cancel and give

```math
\begin{aligned}
 \log L(x_U)
 &\ge -k\int f\log f\,d\mu
        +\sum_j b_j\int\log h_j\,d\lambda
        +\sum_{ii'\in E(T)}\mathbb E_P\log p_{ii'}\\
 &\ge -k\int f\log f\,d\mu+\sum_j b_j\int\log h_j\,d\lambda .
 \end{aligned}                                                    \tag{3}
```

The last terms discarded are nonnegative since $`p_{ii'}`$ are
the respective marginal densities. Taking $`f`$ proportional to
$`\prod_j h_j^{b_j/k}`$ proves (2).

## The incidence count

For an integer $`s\ge0`$ let $`d_s=\mathbb E D_S\log D_S`$ where
$`D_S`$ is the common-neighbor density on $`s`$ independent point
variables, including $`D_\varnothing=1`$. The column degree condition
makes these probability densities with consistent marginals.
Thus $`0=d_0=d_1\le d_2\le\cdots`$ by conditional Jensen.

Use $`f(x)=D_{U+x}/D_U`$ in (3), then use $`D_U`$ as density in
Jensen's inequality for the logarithm of $`t`$. Under these choices
$`(x_U,x)`$ has density $`D_{U+x}`$. Hence $`\log f`$ has expectation
$`d_{u+1}-d_u`$, $`\log h_j`$ has expectation $`d_{r_j+1}-d_{r_j}`$,
and $`\log D_{R_j}`$ has expectation $`d_{r_j}`$. We obtain

```math
\log t \ \ge\
 \sum_{j\in J}\left(d_{r_j}+b_j(d_{r_j+1}-d_{r_j})\right)
                         -d_u-k(d_{u+1}-d_u).                   \tag{4}
```

All terms in the sum are nonnegative. Those with $`R_j=U`$ alone
cover both subtractions by (1), and when $`U`$ is empty the two
subtractions vanish automatically. Thus $`t\ge1`$ as required.

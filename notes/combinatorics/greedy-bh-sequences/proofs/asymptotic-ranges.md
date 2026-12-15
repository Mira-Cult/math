# Asymptotic bounds in different order regimes

Write $`g_i=\gamma_i(h)`$. For integers $`j,h\ge1`$, define

```math
P(v)=\sum_i\max(v_i,0),\quad N(v)=P(-v),\quad
L_j(h)=\#\{v\in\mathbb Z^j:P(v)\le h,\ N(v)\le h\}.
```

The signed collision criterion from the [companion paper](../paper/paper.tex) turns each rejected integer into a bounded signed representation by earlier terms. The count $`L_j(h)`$ is a natural scale for these witnesses. For fixed $`h`$ and growing $`j`$,

```math
L_j(h)\sim \frac{j^{2h}}{(h!)^2}.
```

Indeed the main contribution chooses $`h`$ positive and $`h`$ negative coordinates, all of magnitude one. The results below distinguish the relative order $`h/j`$ and the smaller transition scale $`h/j^{2/3}`$.

## Uniform estimates for every order

**Uniform counting theorem.** For every integer order $`h\ge2`$,

```math
\limsup_{j\to\infty}\ \sup_{h\ge2}\frac{\gamma_{j+1}(h)}{L_j(h)}
\le\frac1{e^2-1}.
```

For every fixed finite $`B>0`$, restricting to $`h\le Bj`$ makes the limiting inequality strict. If $`h/j\to0`$, then $`\gamma_{j+1}(h)/L_j(h)\to0`$.

Every integer below $`g_{j+1}`$ has a signed witness. A pair consisting of a signed vector and multiplier represents at most one integer. Appending the multiplier as a final negative coordinate gives the count

```math
g_{j+1}\le1+\frac{L_{j+1}(h)-L_j(h)}2.
```

For a uniform vector counted by $`L_j`$, the number $`K`$ of strictly positive coordinates has weights

```math
\binom jk\binom hk\binom{h+j-k}{j-k}.
```

Adding one coordinate yields

```math
\frac{L_{j+1}-L_j}{2L_j}=h\,\mathbb E\frac1{j+1-K},\qquad
\frac h{j+1}\le h\,\mathbb E\frac1{j+1-K}\le\frac{2h}{j+1}.
```

The last inequality follows by comparing these weights to $`\binom jk^2`$, which downweights larger $`k`$. This proves the sparse limit when $`h/j\to0`$.

For $`h/j\to\lambda\in(0,\infty)`$, normalize the signed coordinates by a geometric law. Write

```math
\lambda=\frac q{1-q^2},\qquad r=\frac{1-q}{1+q}.
```

Independent signed coordinates $`Z_i`$ with $`\Pr(Z_i=z)=rq^{|z|}`$ describe the limit of a uniform signed vector conditioned on its positive and negative budgets. Chronological rejection then bounds the density of previously rejected integers by a weighted sum of the distribution of $`S=\sum_i x_iZ_i`$, where the normalized place ratios satisfy $`x_i\le r^i`$. Conditioning on the last nonzero coordinate converts the counting inequality into an explicit scalar bound. Its maximum on every compact positive range of $`h/j`$ is strictly less than $`1/(e^2-1)`$. For $`h/j\to\infty`$, the large-order argument below gives the endpoint constant. This proves the uniform theorem by subsequence selection.

The same witness method, with a square-root weight and a sharper control of the normalized random sum, gives the one-third estimate below. Combining it with this uniform bound gives a pointwise inequality at every order.

## Simultaneously large order and index

When $`j\to\infty`$ and $`h/j\to\infty`$,

```math
\limsup\frac{\gamma_{j+1}(h)}{L_j(h)}\le\frac1{e^2-1}.
```

If $`h/j^{3/2}\to\infty`$, then $`L_j(h)`$ may be replaced by

```math
V_jh^j,\qquad V_j=\frac{\binom{2j}j}{j!}.
```

Throughout $`h/j\to\infty`$ there is also the exponential-scale bound

```math
\limsup\left(\frac{j!\,\gamma_{j+1}(h)}{h^j}\right)^{1/j}\le4.
```

The exact signed-vector count is

```math
L_d(h)=\sum_{k=0}^d\binom dk\binom hk\binom{h+d-k}{d-k}.
```

Its adjacent ratio obeys $`L_{d+1}/L_d\ge4h/(d+2)`$ when $`d\le h/2`$. Comparing each summand with the simplex-volume count gives

```math
\exp(d/(2h)-d^3/h^2)\le\frac{L_d(h)}{V_dh^d}
\le\exp(d/(2h)+d^3/(8h^2)).
```

The rejection count bounds $`g_{j+1}`$ by the number of available signed witnesses. To estimate this count with nonuniform place ratios, order the coordinates by their positive weights and compare integer points in a weighted simplex with its volume. The digit ratios are bounded by a monotone sequence whose geometric mean is controlled by the adjacent $`L_d`$ ratios. Iterating the resulting mean inequality produces the factor $`1/(e^2-1)`$. The volume comparison above gives the $`V_jh^j`$ normalization and the base-four estimate. These arguments do not assume that the index lies beyond a quasipolynomial onset.

## Sparse order and the $`j^{2/3}`$ transition

When $`h\to\infty`$ and $`h=o(j)`$, the pointwise bound improves to

```math
\limsup\frac{j\,\gamma_{j+1}(h)}{hL_j(h)}<\frac3{10}.
```

If $`h/j^{2/3}\to\lambda\in[0,\infty)`$, then

```math
\frac{L_j(h)}{j^{2h}/(h!)^2}\longrightarrow e^{2\lambda^3/3}.
```

Thus for $`h=o(j^{2/3})`$ the denominator $`L_j(h)`$ can be replaced by $`j^{2h}/(h!)^2`$ in the bound. By taking subsequences at each fixed order, one obtains

```math
\limsup_{h\to\infty}\ \limsup_{j\to\infty}
\frac{h!(h-1)!\,\gamma_{j+1}(h)}{j^{2h-1}}<\frac3{10}.
```

The proof refines the uniform witness count at the smaller scale $`h/j`$. A vector counted by the asymmetric budget $`P(w)\le h,\ N(w)\le h-1`$ has a highest occupied coordinate. Its location, after the rescaling $`U_i=\exp(-2(h/j)(j-i))`$, converges to a uniform variable on $`[0,1]`$. Conditioning on that last coordinate makes its sign asymptotically balanced. A coupling compares the two conditional signed sums, and a fourth-root fractional moment bounds the total weight of chronological witnesses. The limiting profile estimate is

```math
2\eta\sum_{r\lt i}a_r^2\le M^2\bigl(1/2+\log(u/M)\bigr),
\qquad \eta=h/j,
```

when $`U_i\to u`$ and the normalized place ratio tends to $`M`$. An explicit scalar inequality bounds the two conditional fourth-root moments by $`1.2025`$ below $`u=0.8`$ and by $`1.19`$ above it. Integrating against the limiting uniform law gives a strict constant below $`1.2/4=0.3`$.

For the normalization, choose $`q`$ so that $`h/j=q/(1-q^2)`$. The independent signed-geometric law and a two-dimensional local central limit estimate give

```math
L_j(h)\sim\frac{q^{-2h}}{2\pi h}
\left(\frac{1+q}{1-q}\right)^j.
```

Since $`q=(h/j)-(h/j)^3+O((h/j)^5)`$, taking logarithms and using Stirling's formula yields

```math
\log\frac{L_j(h)}{j^{2h}/(h!)^2}
=\frac{2h^3}{3j^2}+O(h^5/j^4)+o(1),
```

which proves the transition formula.

## A common one-third improvement

For every sequence with $`j\to\infty`$ and $`h/j\to0`$,

```math
\limsup\frac{j\,\gamma_{j+1}(h)}{hL_j(h)}<\frac13.
```

At each fixed $`h\ge3`$ this gives

```math
\limsup_{n\to\infty}\frac{h!(h-1)!\,\gamma_n(h)}{n^{2h-1}}<\frac13.
```

Together with the order-two bound below, it follows that

```math
\sup_{h\ge2}\limsup_{n\to\infty}
\frac{h!(h-1)!\,\gamma_n(h)}{n^{2h-1}}<\frac13.
```

The fixed-order proof counts chronological witnesses on a support of $`2h-1`$ earlier marks. On each support the negative signs form an intersecting family, because the negative positions carry more than half the total weight when the rejected integer exceeds every mark in its witness. The cyclic Erdős–Ko–Rado argument bounds this family by a fraction $`(h-1)/(2h-1)`$. A weighted witness count improves the coefficient further. At the growing-order sparse endpoint, the preceding $`3/10`$ estimate applies. At order two, a separate ranked-profile argument supplies a strict bound. These cases cover all subsequences and yield the common strict inequality.

There is also a bound uniform in all orders and relative scales:

```math
\limsup_{j\to\infty}\ \sup_{h\ge2}
\frac{j\,\gamma_{j+1}(h)}{hL_j(h)}<\frac13.
```

Along every sequence with $`h/j\to\lambda\in(0,\infty)`$, the limsup is at most $`0.3298505807`$. If $`h/j\to0`$, use the sparse one-third theorem. If $`h/j\to\infty`$, the uniform $`1/(e^2-1)`$ theorem makes the normalized ratio tend to zero. It remains to handle compact positive $`h/j`$ ranges. The signed-geometric limit gives $`S=\sum_i x_iZ_i`$ with independent $`\Pr(Z_i=z)=rq^{|z|}`$, and $`x_i\le r^i`$. Weight chronological witnesses by $`\sqrt{u/g_{j+1}}`$ and condition on the first nonzero reversed coordinate. The resulting witness sum is bounded by a geometric series whose terms are controlled by a one-variable function of the second moment of the remaining coordinates. A rational subdivision of $`q`$ and the coordinate scale reduces this to finitely many inequalities. The exact checker [all_ratios.py](../replay/all_ratios.py) gives the stated maximum. Combining compact and endpoint ranges proves the uniform strict bound. In particular, for all sufficiently large $`j`$ and every $`h\ge2`$,

```math
\gamma_{j+1}(h)\lt L_j(h)\min\left(\frac{h}{3j},0.157\right).
```

The elementary fixed-order estimate, valid for every $`h\ge3`$, is

```math
\gamma_n(h)\le\frac{h-1}{2h-1}\frac{n^{2h-1}}{h!(h-1)!}
+O_h(n^{2h-2}).
```


Ramanan’s public release proves, for every fixed $`h\ge3`$,
$`\gamma_n(h)\le B_h n^{2h-1}+O_h(n^{2h-2})`$, where
$`B_h=[1-(h+1)2^{1-3h}]/((h-2)!(h+1)!)`$.
The coefficient in the displayed bound above, $`A_h=(h-1)/((2h-1)h!(h-1)!)`$, is strictly smaller:
$`A_h/B_h=(h+1)/((2h-1)(1-(h+1)2^{1-3h}))<1`$ for $`h\ge3`$.
For $`h=3`$, the two coefficients are $`1/30`$ and $`21/512`$, respectively. Ramanan’s result is a fixed-order bound; the uniform and growing-order statements here have separate quantifiers. This comparison is with his public, Lean-formalized release, which is not peer-reviewed ([pinned manuscript, Theorem 1](https://github.com/Govindest/greedy-bh-coefficient/blob/3d6672d0ae5ad04c7e70cce24ab217bdca321c68/snapshot/manuscript.tex); [Palomar record](https://delphi.science/r/palomar/PALOMAR-2026-12-05-000076)).

At order two, put $`a_n=1+\gamma_{n-1}(2)`$, the Mian–Chowla sequence translated to begin at one. The sharper result is

```math
\limsup_{n\to\infty}\frac{6a_n}{n^3}<0.997.
```

Two recent public formalization artifacts report strict improvements below the classical $`1/6`$ cubic coefficient: a Nov. 28, 2026 issue states $`\limsup 6a_n/n^3 < 1-1/200000`$ ([Formal Conjectures issue #8595](https://github.com/google-deepmind/formal-conjectures/issues/8595)), and a Dec. 7 repository snapshot states $`\limsup a_n/n^3 \le 1/6-1/12{,}000{,}000`$ for greedy Sidon sequences from finite Sidon prefixes ([README and manuscript snapshot](https://github.com/rprboson/Erdos340/tree/c05138e1d8c849a221551dc47b88989267638edc)). These reported constants are weaker than $`0.997`$ in the normalization above. Both artifacts are unrefereed and have not been independently checked here; neither changes the cubic scale or settles the exponent in Erdős Problem 340.

The fixed-order bounds improve the leading coefficient at the displayed power but do not prove that this power is optimal. In particular, the growth exponent in Erdős Problem 340 remains open.

## Short windows in the index

Define the normalized ratio

```math
B_i(h)=\frac{i\,\gamma_{i+1}(h)}{hL_i(h)}.
```

There are absolute $`C,\delta,\epsilon>0`$ and $`j_0`$ such that for every $`j\ge j_0`$ and every $`h\ge3`$, at least a $`\delta`$ proportion of the integer indices $`i\in[j,j+Cj/h]`$ satisfy

```math
B_i(h)<\frac14-\epsilon.
```

For every order $`h\ge2`$, the same conclusion holds with $`0.799/3`$ as the threshold. Thus when order and index are comparable, some favorable index occurs in a bounded-length window. The proportion statement also applies when the window is longer, after reducing $`\delta`$ by a fixed factor.

The proof first treats fixed orders. The one-third bound gives an upper envelope, and harmonic weighting of rejected integers shows that a long stretch above a proposed lower threshold would overproduce witnesses. At order two the harmonic argument below supplies the needed threshold. For growing orders with $`j/h`$ large, the sparse-window theorem gives a stronger threshold $`1/5`$. The remaining range has $`h/j`$ in a compact subinterval of $`(0,1]`$. If no short interval contained a value below $`1/4-\epsilon`$, extract a two-sided profile $`B_{j+s}\to a_s\in[1/4,1/3]`$. The signed-geometric limit gives a distributional constraint on each profile. A trigonometric test function contradicts the assumed lower profile. The finite scalar inequalities are certified on a rational subdivision by [windows.py](../replay/windows.py). The reduction to the compact profile and the signed-geometric limit are analytic; the script checks only the resulting finite inequalities.

For each fixed $`h\ge3`$, an earlier theorem gives some absolute window proportion once $`j\ge Rh`$, with threshold $`1/4`$. In particular,

```math
\sup_{h\ge3}\liminf_{n\to\infty}
\frac{h!(h-1)!\,\gamma_n(h)}{n^{2h-1}}\le0.2499.
```

At order two the corresponding liminf is at most $`0.799`$. The unrestricted short-window theorem above removes the condition $`j\ge Rh`$ and supplies a strict margin below $`1/4`$ for all orders $`h\ge3`$.

## Growing-order short windows

There are absolute $`C,\delta>0`$ such that, whenever both $`h`$ and $`j/h`$ are sufficiently large, at least a $`\delta`$ proportion of the integers $`i\in[j,j+Cj/h]`$ satisfy

```math
\frac{i\,\gamma_{i+1}(h)}{hL_i(h)}<\frac15.
```

Consequently

```math
\limsup_{h\to\infty}\liminf_{j\to\infty}
\frac{h!(h-1)!\,\gamma_{j+1}(h)}{j^{2h-1}}
\le0.19995.
```

The pointwise sparse-order theorem has a limsup at both scales and gives the weaker $`3/10`$ constant. The window proof assumes a long run above $`0.19995`$. The sparse pointwise estimate bounds the same normalized values from above by less than $`1.5\cdot0.19995`$. Within such a run, count ratios yield two-sided control of the normalized place profile. The last occupied coordinate again has an approximately uniform exponential coordinate. A periodic majorant for the resulting harmonic weights forces a fixed saving on the mean witness weight, contradicting the assumed long run. This gives the positive proportion of favorable indices without a quasipolynomial-onset assumption.

## Harmonic windows for the Sidon sequence

For $`h=2`$, let $`a_n=1+\gamma_{n-1}(2)`$ and $`F(x)=\#\{n:a_n\le x\}`$. Define

```math
\theta=2\int_{0\lt u\lt v<1}\frac{du\,dv}{1+v^3-u^3},\qquad
0.79894<\theta<0.799.
```

For every $`\lambda>\theta`$, there are constants $`C>1`$ and $`\delta>0`$ such that every sufficiently late multiplicative interval $`[M,CM]`$ contains at least a $`\delta`$ proportion of indices with

```math
6a_n/n^3<\lambda.
```

In particular $`\liminf 6a_n/n^3\le\theta`$. Moreover, for every $`0<\xi<\theta^{-1/3}`$, there is $`K>1`$ such that in every sufficiently late interval $`[X,KX]`$, the set of $`t`$ satisfying

```math
F(t)\ge\xi(6t)^{1/3}
```

contains an interval of logarithmic length bounded below independently of $`X`$. One may take $`\xi=1.077`$.

The proof weights rejected integers $`x`$ by $`1/x`$. A missing value has a chronological representation $`a_j+a_k-a_i`$ with $`i<j<k`$. If all late values obey $`6a_k/k^3\ge\lambda`$, summing these weights over a long interval gives at least $`3\log(N/M)-O(1)`$. Replacing the unknown sequence by a cubic profile at the lower edge of this assumed range and integrating the reciprocal witness weights gives an upper bound with coefficient $`\theta`$. The defining integral then contradicts $`\lambda>\theta`$. The counting-function conclusion follows by converting favorable indices into intervals on the cubic scale and varying the multiplicative window. Yu's recent two-scale theorem gives a complementary statement: for every sufficiently large $`x`$, the bound $`F(t)\ge1.01(6t)^{1/3}`$ holds at at least one of $`t=x`$ and $`t=3x/5`$, and hence on a set of lower logarithmic density at least $`1/2`$ ([Theorem 1 and equation (1)](https://doi.org/10.5281/zenodo.24720993)). Here, by contrast, every sufficiently late multiplicative window contains an interval of uniformly positive logarithmic length on which the larger factor $`1.077`$ holds. These window guarantees have different quantifiers; neither is asserted to imply the other. The exponent in Erdős Problem 340 is not settled by this result.

## Limits of the asymptotic bounds

The estimates improve constants in upper bounds at fixed powers and locate favorable indices in short or multiplicative windows. They do not determine the true growth exponent of the fixed-order sequence, including the Sidon case. The constants in the uniform-window theorem are absolute but not optimized. The sparse limit requires $`h\to\infty`$ and $`h=o(j)`$, while the fixed-order results take $`h`$ fixed before sending the index to infinity. No interchange of these limits is asserted.

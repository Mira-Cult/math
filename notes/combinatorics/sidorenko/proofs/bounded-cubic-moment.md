# Extension to an arbitrary bounded third moment

Use the graph, degree hypotheses, laws and notation of the
cubic-moment neighbourhood proof for $`H_0`$.
All equation references prefixed by C are to that proof.

**Proposition.** Uniformly for every fixed finite $`M`$ and
all nonnegative rectangular biregular kernels $`W`$ with degree
one and $`\mathbb E W^3\le M`$,

```math
t(H,W)\ge1+(5-o_M(1))x,\qquad x=t(C_4,W)-1\downarrow0 .
\qquad\text{(1)}
```

In particular for every $`M`$ some $`c_M>0`$ suffices for
$`t(H,W)\ge1+4x`$ when $`x\le c_M`$ under that moment bound.
This permits unbounded higher moments, rank and contrast. It
does not resolve the unrestricted question.

It suffices to work with finite data, by finite product partition
approximation in $`L^3`$, with both degrees preserved and the
third moment nonincreasing. The densities converge by telescoping
and Hölder at each variable. Suppose along some sequence of finite
data and some fixed $`\alpha>0`$ we have

```math
x=\epsilon^4>0,\qquad \epsilon\longrightarrow0,\qquad
 t(H,W)\le1+(5-\alpha)x .
\qquad\text{(2)}
```

All $`o`$'s below are along this sequence. Bounds denoted by $`O`$
may depend on $`M`$. The norm $`b=\|U\|_3`$ for $`U=W-1`$ is
bounded but need not tend to zero.

## Removing concentration at height of order $`\epsilon^{-2}`$

For each fixed $`c>0`$ we claim

```math
\|W1_{\{W>c/\epsilon^2\}}\|_{S_4}=o(\epsilon).
\qquad\text{(3)}
```

First the kernel $`V=W1_{\{W\le1/\epsilon\}}`$ satisfies
$`t(H,V)\ge1-o(1)`$. Its degree functions are at most one.
The deleted part has mean at most $`M\epsilon^2`$, so
$`\|V-1\|_{S_4}=O(\epsilon)`$ by (C2).
Consider the rung operator with kernel $`V(u,v')V(u',v)`$
on the unnormalized law $`V\,d\mu d\nu`$. Its fifth trace is
$`t(H,V)`$. Its constant kernel has sole nonzero eigenvalue
$`\mathbb E V=1-O(\epsilon^2)`$. The difference has $`S_4`$
norm $`O(\epsilon)`$. Indeed the two terms linear in $`V-1`$
cost at most $`\|V-1\|_{S_4}`$ each by the two contractive
coordinate embeddings. On product law the term quadratic in $`V-1`$
has $`S_4`$ norm $`\|V-1\|_{S_4}^2`$, by squaring the swapped
tensor product. Multiplication on both sides by $`\sqrt V`$ costs
at most $`1/\epsilon`$. The claimed bound now follows by telescoping
the fifth trace and applying Schatten Hölder.

If (3) fails, pass to a subsequence and truncate the indicated kernel
above $`C/\epsilon^2`$ for some sufficiently large fixed $`C>c`$.
The upper tail has $`L^2`$ norm at most $`\sqrt{M/C}\epsilon`$.
The remaining kernel $`G=W1_{\{c/\epsilon^2<W\le C/\epsilon^2\}}`$
therefore satisfies, with constants allowed to depend on $`c,C`$
and the subsequence,

```math
\|G\|_{S_4}\gtrsim\epsilon,\qquad
 \|G\|_2\lesssim\epsilon,\qquad \mathbb E G\lesssim\epsilon^4 .
```

Consequently $`F=\epsilon^2 G`$ satisfies $`0\le F\le C`$,
$`\mathbb E F\lesssim\epsilon^6`$ and
$`\|F\|_{\rm op}\gtrsim\epsilon^3`$, since
$`\|G\|_{S_4}^2\le\|G\|_{\rm op}\|G\|_2`$.

There is a rectangle of product measure comparable to $`\epsilon^6`$
on which the average of $`F`$ is bounded away from zero. To see
this, take nonnegative $`L^2`$-unit vectors $`f,g`$ with
$`\mathbb E F(u,v) f(u)g(v)\gtrsim\epsilon^3`$.
Restricting to
$`a\epsilon^{-3}\le f(u)g(v)\le A\epsilon^{-3}`$
retains at least half the integral for suitably small fixed $`a>0`$
and large fixed $`A`$. The low part costs at most
$`a\epsilon^{-3}\mathbb E F`$ and the high part at most
$`C\epsilon^3\mathbb E f^2g^2/A`$.
Cover the retained pairs by rectangles $`I_j\times J_j`$ where

```math
2^j\le f<2^{j+1},\qquad
 2^{-j-1}a\epsilon^{-3}\le g\le 2^{-j}A\epsilon^{-3}.
```

The $`I_j`$ are disjoint and the $`J_j`$ have bounded overlap.
For $`q_j=\mu(I_j)\nu(J_j)`$, the lower bound on $`fg`$ on
these rectangles and Cauchy–Schwarz give
$`\sum_j\sqrt{q_j}\lesssim\epsilon^3`$.
Their integrals of $`F`$ sum to at least a constant times
$`\epsilon^6`$ by the upper bound on $`fg`$. Hence one nonnull
rectangle has integral at least a constant times
$`\epsilon^3\sqrt{q_j}`$. Since $`F\le C`$ and
$`q_j\lesssim\epsilon^6`$, the claim follows.

Restricting all ten vertices to this rectangle gives
$`t(H,G)\gtrsim\epsilon^{-30}(\epsilon^6)^5=1`$, meaning a
fixed positive lower bound. Indeed under the normalized rectangle
laws the $`H`$ density of $`F`$ is at least $`C^{-10}`$ times
its $`K_{5,5}`$ density, which is at least the twenty-fifth power
of its mean by two applications of Jensen. For small $`\epsilon`$,
$`G+V\le W`$. Thus
$`t(H,W)\ge t(H,G)+t(H,V)`$ contradicts (2). This proves (3).

## Consequences for slices

We will obtain the estimates (C3), (C5) and (C7), with $`o`$
now taken as $`\epsilon\to0`$ under (2). The estimates
$`\|N\|_2=O(\epsilon^{3/2})`$, $`\mathbb E N^3=O(x)`$
and (C7) already follow unchanged from their proofs, with constants
depending on $`M`$.

For fixed $`c>0`$, write $`U=U_0+U_1`$, with
$`U_1=W1_{\{W>c/\epsilon^2\}}`$.
For sufficiently small $`\epsilon`$, $`|U_0|\le c/\epsilon^2`$,
and both summands have all row and column $`L^1`$ norms at most two.
By (3), $`\|U_1\|_{S_4}=o(\epsilon)`$.
In $`K=UU^*`$, the three terms involving $`U_0`$ each have
$`L^2`$ norm $`O(\epsilon^2)`$ and pointwise magnitude at most
$`2c/\epsilon^2`$, hence third absolute moment $`O(c\epsilon^2)`$.
The last term $`U_1 U_1^*`$ has $`L^2`$ norm $`o(\epsilon^2)`$
and bounded $`L^4`$ norm, by the row bound on $`d_2`$ from (C3)
applied to $`U_1`$. Consequently $`\|B\|_2^2=\mathbb E K^3 =o(\epsilon^2)`$ on letting $`c\downarrow0`$, proving
$`\|P\|_2=o(\epsilon)`$.

For $`L_y=L(\cdot,y)`$, $`L=U^*U`$, split
$`L=U^*U_0+U^*U_1`$.
The sections of the first part have $`L^2`$ norm bounded by
$`\epsilon\sqrt{2c/\epsilon^2}`$, with second moment $`O(x)`$.
Those of the second part have second moment $`o(x)`$ and fourth
moment $`O(x)`$ by the proof of (C5). Letting $`c\downarrow0`$
gives $`\mathbb E_y\|L_y\|_2^3=o(x)`$.

We next prove the improvement

```math
\mathbb E_y\|F_y\|_{L^1(Y^2)}^3=o(x),
 \qquad F_y=U^* M_{W(\cdot,y)} U .
\qquad\text{(4)}
```

The norm is at most four since column integrals of $`W`$ are one
and row $`L^1`$ norms of $`U`$ are at most two.
Let $`0<t\le4`$, $`z=t/\epsilon^2`$, and fix $`D>1`$.
Split the multiplier $`W(\cdot,y)`$ into three parts at
$`z/4`$ and $`Dz`$. The low part of the resulting operator has
kernel $`L^1`$ norm at most $`t/4`$, using its $`S_2`$ norm.
The high part has kernel $`L^1`$ norm at most
$`4\mathbb E_u W(u,y)1_{\{W(u,y)>Dz\}}`$.
Its probability of exceeding $`t/4`$, integrated against
$`3t^2dt`$ from zero to four, is therefore
$`O(Mx/D^2)`$, by Markov and integrating first in $`t`$.

Write $`a(u)=\mathbb E_v K(u,v)^2`$, of mean $`x`$.
In the middle part drop rows with $`a(u)>16D\epsilon^2`$;
their contribution in kernel $`L^1`$ is at most
$`4Dz\,x/(16D\epsilon^2)=t/4`$ pointwise in $`y`$.
Let $`G_z`$ be the remaining middle multiplier, as a kernel
on $`X\times Y`$. Let $`E_z`$ be the set of $`y`$ on which the
corresponding kernel $`U^* M_{G_z(\cdot,y)} U`$ has $`L^1`$ norm
greater than $`t/4`$, and put $`p_z=\nu(E_z)`$.
Estimating by the squared $`S_2`$ norm gives

```math
\begin{aligned}
 (t^2/16)p_z
 &\le\int_{y\in E_z}\int_{u,v}
    G_z(u,y)G_z(v,y) K(u,v)^2\\
 &\le Dz\,\big\|a1_{\{a\le16D\epsilon^2\}}\big\|_2
           \|G_z\|_{\rm op}\sqrt{p_z}
 \ \le\ 4D^{3/2} z\epsilon^3\|G_z\|_{\rm op}\sqrt{p_z}.
 \end{aligned}
```

All integrals use the given probability laws. Consequently
$`t^2 p_z\le O_D(\epsilon^2\|G_z\|_{\rm op}^2)`$.
The contribution for $`0<t<Z\epsilon^2`$ to the third-moment
integral is at most $`Z^3\epsilon^6`$, for any fixed $`Z>1`$.
On the remaining range the middle contribution is at most

```math
O_D(x)\int_Z^{4/\epsilon^2}\|G_z\|_{\rm op}^2\,dz .
```

For $`z\le c/\epsilon^2`$, (C2) and
$`\mathbb E G_z=O(z^{-2})`$ bound the norm by
$`O(\epsilon+1/z)`$, so that part of the integral is
$`O(c+1/Z)`$. For $`z>c/\epsilon^2`$ it is $`o(1)`$ by (3)
with threshold $`c/4`$, uniformly by entrywise domination.
If the full norm exceeds $`t`$, at least one of the high or
retained middle norms must exceed $`t/4`$. Dividing by $`x`$
and taking the limit superior, we can first make $`c+1/Z`$
arbitrarily small for fixed $`D`$, then send $`D`$ to infinity.
This proves (4). By (C6) and the interpolation at the end of
the proof of (C5), both assertions of (C5) now follow.

## Two remaining weighted estimates

For $`n(a,y)=\mathbb E_d N(a,y,d)`$ and $`A=Un`$, we claim

```math
\int W A^2=o(x),\qquad \int W A(UL)=o(x).
\qquad\text{(5)}
```

Here products under an integral are pointwise, while $`Un,UL`$
denote operator composition. We have $`0\le n\le1`$,
$`\|n\|_2=O(\epsilon^{3/2})`$, $`\|n\|_3^3=O(x)`$, and

```math
\mathbb E_y\|n(\cdot,y)\|_2^3=o(x)
\qquad\text{(6)}
```

by (C3) and (C5).

For a nonnegative multiplier $`V\le W`$ and any
$`0\le m\le n`$, Cauchy–Schwarz in the row of $`U`$ gives

```math
\int V(Um)^2\le
 4\int d_V(y)\|n(\cdot,y)\|_2^2\,d\nu(y)
 +2\epsilon\|V\|_{S_4}\|m^2\|_2 ,
\qquad\text{(7)}
```

where $`d_V(y)=\mathbb E_u V(u,y)`$.
Indeed $`(Um)^2\le2\int |U(u,a)|m(a,y)^2\,d\nu(a)`$.
Use $`|U|\le1+W=2+U`$ and
$`\|U^*V\|_{S_2}\le\epsilon\|V\|_{S_4}`$.

Fix small $`k>0`$, write $`r(y)=\mathbb E_u W(u,y)^3`$, and cut at

```math
h(y)=\max(k/\epsilon,\epsilon^{-2/3}r(y)^{1/3}).
```

The part of $`\int W A^2`$ where $`W\le h(y)`$ is at most

```math
\epsilon^2\int h(y)\|n(\cdot,y)\|_2^2\,d\nu(y)
 \le O(kx)+o(x)
```

using (6) and Hölder. Every $`V\le W1_{\{W>h\}}`$ has
$`d_V(y)\le r(y)/h(y)^2\le\epsilon^{4/3}r(y)^{1/3}`$.
Hence the first term in (7) is $`o(x)`$ by (6).
Also $`\mathbb E V=O_k(\epsilon^2)`$ so $`\|V\|_{S_4}=O_k(\epsilon)`$
by (C2).

For fixed $`c>0`$, the part above $`h`$ with $`W>c/\epsilon^2`$
contributes $`o(x)`$ by (7) with $`m=n`$, (3), and
$`\|n^2\|_2=O(\epsilon^2)`$. In the remaining part above $`h`$,
split $`n`$ at height $`\lambda>0`$. For the low part use (7)
with $`\|m^2\|_2\le\sqrt{\lambda\mathbb E n^3}`$ at cost
$`o(x)+O_k(\sqrt\lambda\,x)`$. For the high part use the cap
$`c/\epsilon^2`$ and the $`L^2`$ operator norm of $`U`$, at
cost $`c\mathbb E[n^2 1_{\{n>\lambda\}}]=O(cx/\lambda)`$ as
an upper bound. Combining by $`(s+t)^2\le2s^2+2t^2`$, the
limit superior after division by $`x`$ can be made arbitrarily
small by taking $`k,\lambda,c`$ small in this order.
This proves the first bound in (5).

On $`W\le1/\epsilon^2`$, the kernel $`WA`$ restricted to this
set has $`L^2`$ norm $`o(\epsilon)`$ by the first bound.
Pair it with $`\|UL\|_2\le\epsilon^3`$. On the complement the
restricted $`WA`$ has $`S_4`$ norm $`o(\epsilon)`$ by $`|A|\le2`$,
(3), and the four-cycle formula. Pair it by Schatten Hölder
with $`\|UL\|_{S_{4/3}}\le\epsilon^3`$.
This completes (5).

The last estimate needed is

```math
\mathbb E_{u,v}K(u,v)^2
 \left|\mathbb E_{a,e}U(u,a)U(v,e)n(a,e)\right|=o(x).
\qquad\text{(8)}
```

Fix $`c>0`$. Rows with $`d_2(u)>c/\epsilon^2`$ form a set $`I`$
of measure $`O_c(\epsilon^4)`$, using $`\mathbb E d_2^2=O(1)`$.
Then $`\|1_I U\|_{S_4}=o(\epsilon)`$.
Indeed the part of $`W`$ above $`\gamma/\epsilon^2`$ is covered
by (3) for every fixed $`\gamma>0`$, while the remaining part
on $`I`$ has squared $`L^2`$ norm at most
$`\gamma\mu(I)/\epsilon^2`$ by the row degree. The constant
subtracted on $`I`$ has $`L^2`$ norm $`O_c(\epsilon^2)`$.
Letting $`\gamma\downarrow0`$ proves the assertion.
Thus $`\int_{u\in I}K(u,v)^2\,d\mu(u)d\mu(v)=o(x)`$
by Schatten Hölder. The inner absolute value in (8) is at most four,
so either row in $`I`$ costs $`o(x)`$. Outside $`I`$ it is at most
$`O(\epsilon^{4/3})(d_2(u)d_2(v))^{1/3}=O(c^{2/3})`$
by Hölder and interpolation as in the cubic-moment neighbourhood
proof. Sending $`c\downarrow0`$ proves (8).

## Conclusion

Apply the expansion and pointwise lower bound (C8).
The integral of each error term is $`o(x)`$ by precisely the two
overlap calculations there, using (C3), (C5), (C7) as established
above, with (5) here for the consecutive mixed term and (8) here
for the final nonconsecutive term. This gives
$`t(H,W)\ge1+5x-o(x)`$, contrary to (2), proving (1).

## Dependencies

The indexed C-equations refer to the [cubic-moment neighbourhood proof](cubic-moment-local.md).

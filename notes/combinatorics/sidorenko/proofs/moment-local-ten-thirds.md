# The five-rung inequality at bounded moment of order ten thirds

Let $`H=H_0`$, after a cyclic relabelling,
with edges $`a_i b_{i+j}`$ for $`i`$ modulo five and $`j=-1,0,1`$.
Variables in a density sample independently, with probability law
$`\mu`$ on the $`a`$-side and $`\nu`$ on the $`b`$-side.

**Proposition.** Let $`W\ge0`$ be a measurable rectangular kernel
whose row and column integrals are one almost everywhere. Set
$`x=t(C_4,W)-1`$. Uniformly over kernels of arbitrary rank with
$`\mathbb E W^{10/3}\le M<\infty`$, as $`x\downarrow0`$,

```math
t(H,W)\ \ge\ 1+5x-O_M(x^{1+1/400}).
\qquad\text{(1)}
```

Consequently, for each $`M`$ there is $`c_M>0`$ such that
$`t(H,W)\ge1+4x`$ whenever $`x\le c_M`$ and the moment bound holds.
Also some absolute $`\delta>0`$ suffices for the conclusion
$`t(H,W)\ge1+4x`$ under the single hypothesis
$`\mathbb E W^{10/3}\le1+\delta`$, retaining the degree conditions.

This uses the rung transfer and its single-coordinate decomposition
from Peng and Wu, [10 December 2026](https://doi.org/10.5281/zenodo.25032663),
§§1 and 4. Their Theorem 4.5 gives the inequality under
$`\mathbb E W^4\le17/16`$. Our assumption allows unbounded fourth
moment and contrast. We make no numerical comparison of constants.
The unrestricted Sidorenko inequality for $`H_0`$ remains open.

## A domination estimate

For finite probability spaces, denote Schatten norms of integral
operators by $`S_p`$, so the $`S_2`$ norm is the kernel $`L^2`$ norm.
Put $`U=W-1`$ and $`\epsilon=\|U\|_{S_4}`$. Both degree functions
of $`U`$ vanish, hence $`x=\epsilon^4`$. We claim that if
$`0\le G\le W`$ and $`\eta=\mathbb E G`$, then

```math
\|G\|_{S_4}\le(1+\sqrt2)\epsilon+2\sqrt\eta.
\qquad\text{(2)}
```

Take $`\eta>0`$, since otherwise the claim is immediate. Let $`d,e`$
be the row and column integrals of $`G`$, and $`D=\{d(u)e(v)>\eta\}`$.
Its product measure is at most $`\eta`$. Write $`V=U1_D`$.
The row sections of $`D`$ are nested in order of $`d`$. Thus
$`(VV^*)(u,u')=(VU^*)(u,u')`$ when $`d(u)\le d(u')`$. Splitting
the squared integral by this order gives

```math
\|V\|_{S_4}^4\le2\|VU^*\|_{S_2}^2
 \le2\|V\|_{S_4}^2\epsilon^2 .
```

For nonnegative kernels $`S_4`$ is monotone under pointwise
domination, by the four-cycle formula. Therefore
$`\|G1_D\|_{S_4}\le\|W1_D\|_{S_4}\le\sqrt\eta+\sqrt2\epsilon`$.
For $`L=G1_{D^c}`$, with product-law kernel inner product,

```math
\|L\|_{S_4}^4\le\langle LL^*L,W\rangle
 \le\epsilon\|L\|_{S_4}^3+\int d(u)e(v)L(u,v)\,d\mu\,d\nu
 \le\epsilon\|L\|_{S_4}^3+\eta^2.
```

Here the three-edge path integral with the constant kernel is
bounded using the two endpoint degrees, and the other term uses
Schatten Hölder. This implies $`\|L\|_{S_4}\le\epsilon+\sqrt\eta`$,
which proves (2).

## The two blocks of the rung transfer

Continue with finite data. Assume $`0<\epsilon<1`$, since
$`\epsilon=0`$ forces $`W=1`$. All $`O`$-constants below may depend
on $`M`$ alone. Write $`d\pi(u,v)=W(u,v)\,d\mu(u)d\nu(v)`$.
On the probability space of rungs with law $`\pi`$, use the
self-adjoint operator $`T`$ with kernel $`W(u,v')W(u',v)`$ between
$`(u,v)`$ and $`(u',v')`$. Thus

```math
t(H,W)=\mathrm{tr}T^5,\qquad
 \langle1,T1\rangle=1+x,\qquad T1=1+F,\quad F=UU^*U.
```

In the last identity $`F`$ denotes its kernel evaluated at the rung,
of product-law $`L^2`$ norm at most $`\epsilon^3`$.
Also $`\|T\|_{S_2}\le\|W\|_3^3=O(1)`$. Indeed the squared kernel
integral on the rung law is a rectangle with edge exponents
$`1,2,1,2`$ in cyclic order, to which Hölder applies in each variable.

Write $`T=P+S+K`$ with kernels

```math
1,\qquad U(u,v')+U(u',v),\qquad U(u,v')U(u',v),
```

respectively. Since the coordinate embeddings into $`L^2(\pi)`$
are isometries, $`\|S\|_{S_4}\le2\epsilon`$.
For sets of rungs $`I,J`$ a subscript $`IJ`$ means the block with
output in $`I`$ and input in $`J`$, retaining unnormalized laws.
If $`W\le c_I,c_J`$ on the respective sets, then

```math
\|K_{IJ}\|_{S_4}\le\sqrt{c_I c_J}\,\epsilon^2.
\qquad\text{(3)}
```

Indeed on product law the square of the operator with kernel $`K`$
is $`UU^*\otimes U^*U`$, giving $`S_4`$ norm $`\epsilon^2`$.
Passing to the restricted rung laws multiplies the kernel by
$`\sqrt{W1_I}`$ and $`\sqrt{W1_J}`$ at its ends.

Discard the rungs in $`D_0=\{W>\epsilon^{-7/4}\}`$, and split the
retained set $`E`$ into

```math
L=\{W\le\epsilon^{-19/20}\},\qquad A=E\setminus L .
```

Here $`L`$ is a set, and the earlier kernel in the proof of (2)
is no longer used. Set $`G=\{r\in E:W(r)>\epsilon^{-38/25}\}`$,
so $`G\subseteq A`$, and write $`A'=A\setminus G`$.
For any $`I`$, put $`W_I=W1_I,\ \eta_I=\pi(I)`$.
For $`I\subseteq\{W>t\}`$ the moment bound gives

```math
\eta_I\le M t^{-7/3},\qquad \|W_I\|_{S_2}^2\le M t^{-4/3}.
\qquad\text{(4)}
```

Thus

```math
\eta_{D_0}=O(\epsilon^{49/12}),\quad
 \eta_A=O(\epsilon^{133/60}),\quad
 \|W_A\|_{S_4}=O(\epsilon),\quad
 \|W_G\|_{S_2}=O(\epsilon^{76/75}).
\qquad\text{(5)}
```

The $`S_4`$ estimate uses (2).

Write $`T_E=T_{EE}`$, $`P_E=P_{EE}`$, and let $`\mathbf1`$
denote the constant function on $`E`$. We have

```math
\|T_E\mathbf1-\mathbf1\|_2=O(\epsilon^{2+1/24}),\qquad
 \|T_E1_A\|_2=O(\epsilon^{2+1/24}).
\qquad\text{(6)}
```

For the first, the norm of $`F`$ on $`E`$ is at most
$`\epsilon^{-7/8}\epsilon^3=\epsilon^{17/8}`$, and deleting
the input $`D_0`$ costs at most $`\|T\|_{S_2}\sqrt{\eta_{D_0}}`$.
For the second, the $`P,S`$ terms cost at most
$`\eta_A+2\epsilon\sqrt{\eta_A}`$. For $`K`$, the image of $`1_A`$
before restricting output is the kernel $`U W_A^* U`$. Its
product-law $`L^2`$ norm is at most
$`\epsilon^2\|W_A\|_{S_4}=O(\epsilon^3)`$ by Schatten Hölder, and
the output restriction costs at most $`\epsilon^{-7/8}`$.

## Restoring the constant kernel except on the low block

Set $`Z=T_E-P_E`$. By (3), $`\|Z\|_{S_4}=O(\epsilon^{1/4})`$.
Writing $`n=\pi(E)`$, we have

```math
a=\langle\mathbf1,Z\mathbf1\rangle
 \ge x-\eta_{D_0}^2-2\int_{D_0}F\,d\pi
 \ge x-O(\epsilon^{25/6}).
```

Indeed $`T`$ has nonnegative kernel, and the absolute integral
of $`F`$ on $`D_0`$ is bounded by
$`\epsilon^3\|W_{D_0}\|_{S_2}`$ by (4).
In particular $`a\ge0`$ and $`\|Z\|_{\rm op}\le n`$ for sufficiently
small $`\epsilon`$. For $`m_j=\langle\mathbf1,Z^j\mathbf1\rangle`$,
expanding cyclic words gives

```math
\mathrm{tr}T_E^5
 =n^5+5n^3 a+5(n^2m_2+na^2+nm_3+a m_2+m_4)
 +\mathrm{tr}Z^5 .
```

The parenthesis is nonnegative since $`m_3\ge-nm_2`$. Hence

```math
t(H,W)\ge\mathrm{tr}T_E^5
 \ge1+5x+\mathrm{tr}Z^5-O(\epsilon^{49/12}).
\qquad\text{(7)}
```

The first inequality again uses the nonnegative kernel.

We may replace $`Z`$ here by $`D=T_E-P_{LL}`$, extending the low
block by zero. For $`0\le t\le1`$ put
$`Z_t=Z+t(P_E-P_{LL})`$. These operators have bounded norm,
and uniformly in $`t`$,

```math
\|Z_t^2 1_A\|_2+\|Z_t^2 1_L\|_2=O(\epsilon^{2+1/24}).
```

In fact (6) gives $`\|Z_t1_A\|_2=O(\epsilon^{2+1/24})`$, and
$`Z_t\mathbf1=tn\,1_A+O_{L^2}(\epsilon^{2+1/24})`$
by (6), $`1-n=\eta_{D_0}`$, and (5). Apply $`Z_t`$ once more.
Consequently

```math
\frac{d}{dt}\mathrm{tr}Z_t^5
 =5\left(\|Z_t^2 1_A\|_2^2+
 2\langle Z_t^2 1_A,Z_t^2 1_L\rangle\right)
 =O(\epsilon^{49/12}).
\qquad\text{(8)}
```

## The remaining block words

Write

```math
D=\begin{pmatrix}R&J\\J^*&B\end{pmatrix},\qquad
 R=T_{AA},\quad J=T_{AL},\quad B=T_{LL}-P_{LL}.
```

By (3) and (5),

```math
\|J\|_{S_4}=O(\epsilon^{13/20}),\qquad
 \|B\|_{S_4}=O(\epsilon).
\qquad\text{(9)}
```

Here and below the constant blocks have $`S_4`$ norm
$`\sqrt{\eta_I\eta_J}`$. Write
$`f=J1_L`$, $`g=JT_{LL}1_L`$ on $`A`$. From (6) and the bounded
operator norms we obtain

```math
\|f-1_A\|_2+\|g-1_A\|_2+\|R1_A\|_2+\|J^*1_A\|_2
 =O(\epsilon^{2+1/24}).
\qquad\text{(10)}
```

Indeed $`J1_L`$ and $`T_{LL}1_L`$ are the two restrictions of
$`T_E\mathbf1-T_E1_A`$.

Expand $`\mathrm{tr}D^5`$ as the sum over cyclic words
of length five on the two sets $`A,L`$. Words with no consecutive
$`L`$'s are nonnegative, since they use only $`R,J,J^*`$.
Up to cyclic rotation the remaining possibilities are as follows.

* $`LLLLL`$ and $`ALLLL`$ have absolute contributions at most
  $`\|B\|_{S_4}^5`$ and $`\|J\|_{S_4}^2\|B\|_{S_4}^3`$, respectively,
  hence $`O(\epsilon^{43/10})`$.
* $`AAALL`$ contributes $`\mathrm{tr}(R^2 J B J^*)`$,
  bounded below by $`-\|Rf\|_2^2`$ since using $`T_{LL}`$ in place
  of $`B`$ gives a nonnegative integral. Likewise $`ALALL`$ contributes
  $`\mathrm{tr}(J J^* J B J^*)\ge-\|J^* f\|_2^2`$.
  Both losses are $`O(\epsilon^{49/12})`$ by (10).
* $`AALLL`$ contributes $`\mathrm{tr}(R J B^2 J^*)`$.
  For the part with both $`A`$ positions in $`A'`$,

```math
\|T_{A'A'}\|_{S_4}=O(\epsilon^{12/25}),\qquad
   \|T_{A'L}\|_{S_4}=O(\epsilon^{153/200})
```

  by (3) and (5). Thus this part has absolute value
  $`O(\epsilon^{12/25+2(153/200)+2})=O(\epsilon^{401/100})`$.

For the rest of $`AALLL`$, let $`R'`$ retain the entries of $`R`$
with at least one endpoint in $`G`$, setting the others to zero.
This is a nonnegative kernel bounded by $`R`$. Expanding
$`B^2=(T_{LL}-P_{LL})^2`$ and keeping the two negative terms gives

```math
\mathrm{tr}(R'J B^2 J^*)\ge-2\langle f,R'g\rangle
 \ge-4\langle 1_G,R1_A\rangle-O(\epsilon^{49/12}).
```

For the last step replace $`f,g`$ by $`1_A`$, using (10),
$`\|R'1_A\|_2\le\|R1_A\|_2`$ and $`\|R'\|_{\rm op}\le\|R\|_{\rm op}`$.
It remains to bound this restricted rectangle integral.

The three terms $`P,S,K`$ give

```math
\langle1_G,R1_A\rangle
 \le\eta_G\eta_A+2\|U\|_{10/3}(\eta_G\eta_A)^{7/10}
 +\epsilon^2\|W_G\|_{S_2}\|W_A\|_{S_4}.
\qquad\text{(11)}
```

For $`S`$ the integrand for either summand reduces to $`U`$ times
the product of a degree of $`W_G`$ and a degree of $`W_A`$.
These degrees lie in $`[0,1]`$ with the corresponding means, so
ordinary Hölder gives the stated bound. For $`K`$ pair $`W_G`$
with $`U W_A^* U`$ as in (6). By (4),
$`\eta_G\eta_A=O(\epsilon^{1729/300})`$.
Thus the second term of (11) is $`O(\epsilon^{12103/3000})`$,
and the last is $`O(\epsilon^{4+1/75})`$ by (5).
Both exponents exceed $`401/100`$.

All words together give
$`\mathrm{tr}D^5\ge-O(\epsilon^{401/100})`$.
Combining with (7)–(8) proves (1).

## Limit and moment-only consequence

For general probability spaces use conditional expectations on
finite product partitions converging in $`L^{10/3}`$, available
by rectangle-simple approximation. The degree hypotheses and
moment bound persist. The two densities converge by telescoping
and Hölder in each variable of degree at most three, so the uniform
bound passes to the limit.

Finally $`x^{1/2}\le\|U\|_2^2=\mathbb E W^2-1\le (\mathbb E W^{10/3})^{3/5}-1`$. With $`M=2`$, choosing
$`\delta\in(0,1]`$ small enough now gives the last assertion.

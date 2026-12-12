# A three-neighbor entropy bound

For $`H=H_0`$ use rows $`0,\ldots,4`$ and columns
$`5,\ldots,9`$, joining row $`i`$ to column $`j`$ when $`j-i`$
is $`0,1`$ or $`-1`$ modulo five.

**Theorem.** For every nonnegative measurable kernel $`G`$ on a
product of probability spaces with laws $`\mu,\nu`$ and finite
third moment,

```math
\|G^{75/77}\|_{L^{77/52}(\nu)\to L^{77/25}(\mu)}^{77/5}
 \le t(H,G).
\qquad\text{(1)}
```

The kernel power is pointwise. In particular if $`0\le G\le1`$
then testing with constants gives

```math
t(H,G)\ge(\mathbb E G)^{77/5}.
```

The target exponent $`15`$ remains open.

## Two laws with prescribed edge marginals

First use finite spaces. Fix any row-column law $`\pi`$.
Use its row and column marginals as reference measures and let
$`[S]`$ denote relative entropy of a tuple $`S`$ against the
corresponding product measure. We write tuples by concatenation.
Thus $`[U\mid S]=[US]-[S]`$ is expected conditional relative
entropy. It increases under extra conditioning by the conditional
mutual information. Each conditional draw below uses fresh
randomness, so when the input tuple has the prescribed law, its
cost is exactly the given conditional relative entropy.

Let $`r`$ be the relative entropy of $`\pi`$.
Draw a row $`B`$ from its marginal and three columns $`V,W,X`$
independently given $`B`$, each according to $`\pi`$. Put

```math
m_2=[VW],\qquad m_3=[VWX].
```

Draw $`A`$ as another $`B`$ given $`V,W`$, and draw a fresh row
$`C`$ given $`V`$ according to $`\pi`$. This gives a source law
with all six edge marginals $`AV,AW,BV,BW,BX,CV`$ equal to
$`\pi`$. Since $`[BVW]=2r`$, adding $`A`$ costs $`2r-m_2`$.
Consequently

```math
\begin{aligned}
 F&=[ABCVWX]=6r-m_2,\\
 [ACVWX]&=m_3+3r-m_2,\qquad J=[ACWX]\ge r .
 \end{aligned}
\qquad\text{(2)}
```

For the second line one may start with $`VWX`$ and add $`A,C`$
using the same conditional laws. The lower bound uses edge $`AW`$.

**First construction.** Place the source law on vertices

```math
(0,1,2,5,6,9)=(B,A,C,W,V,X).
```

Add the remaining vertices using conditional laws from the source
as follows.

```math
\begin{array}{c|c|c|c}
 \text{new vertex}&\text{ordered inputs}&
 \text{conditional law}&\text{neighbors among earlier vertices}\\\hline
 7&(1,2,5,9)&V\mid A,C,W,X&1,2\\
 3&(2,7,9,5)&A\mid C,V,W,X&7,9\\
 4&(3,2,9,5)&B\mid A,C,W,X&9,5\\
 8&(3,4,2)&V\mid A,B,C&3,4,2
\end{array}
```

For the second line the first step gives $`(2,7,5,9)`$ the law
of $`(C,V,W,X)`$. In this marginal $`W,X`$ may be interchanged,
since the original three columns were drawn independently given
$`B`$ and $`C`$ uses only $`V`$. The next two lines take marginals
from the preceding step together with its inputs. Thus the table
realizes the nine remaining edges, all with law $`\pi`$.

The first line costs $`m_3+3r-m_2-J`$ by (2). The second costs
$`2r-m_2`$ since $`A`$ needs only $`V,W`$. The last two together
cost at most

```math
[B\mid ACWX]+[V\mid ABCWX]=F-J
```

by extra conditioning. Including the initial $`F`$, the total is

```math
K_1\le 17r-4m_2+m_3-2J\le15r-4m_2+m_3 .
\qquad\text{(3)}
```

**Second construction.** Draw row $`0`$ and five independent
columns conditional on it according to $`\pi`$, at cost $`5r`$.
For every other row, draw it using the law of $`B`$ given $`V,W,X`$
with its three neighboring columns as inputs. Each such triple
has the prescribed joint law. Each row costs $`3r-m_3`$, so
all edge laws are again $`\pi`$ with total cost

```math
K_2=17r-4m_3 .
\qquad\text{(4)}
```

The better construction has cost

```math
K\le (4K_1+K_2)/5\le\tfrac{77}5r-\tfrac{16}5m_2.
\qquad\text{(5)}
```

## From entropy to densities

For example, on finite spaces with both degrees of $`G`$ equal
to one, choose $`\pi`$ with density $`G`$ against $`\mu\otimes\nu`$.
Now $`r=\mathbb E G\log G`$, and $`m_k=\mathbb E d_k\log d_k`$
with

```math
d_k(y_1,\ldots,y_k)=\mathbb E_x\prod_{i=1}^k G(x,y_i).
```

Using $`0\log0=0`$, Jensen under the constructed law gives

```math
\log t(H,G)\ge15r-K\ge
 \max\{4m_2-m_3,\ 4m_3-2r\}.
\qquad\text{(6)}
```

In particular $`m_3\le4m_2`$ or $`m_3\ge r/2`$ suffices for
$`t(H,G)\ge1`$. One may also exchange the two sides.

For arbitrary finite positive $`G`$, use a positive edge law
$`\pi`$ and write $`r_0`$ for its relative entropy against
$`\mu\otimes\nu`$, assuming positive atom masses. Write $`l`$
for the sum of the two marginal relative entropies against
$`\mu,\nu`$, so $`r=r_0-l`$. The total entropy against the new
product reference is $`K+5l`$, since the graph has five vertices
on each side. By (5) and Jensen, with $`j=\mathbb E_\pi\log G`$,

```math
\log t(H,G)\ge15j-K-5l
 \ge15j-\tfrac{77}5r_0+\tfrac{52}5l .
```

Take positive $`f,g`$ of $`L^{77/52}`$ norm one on the row and
column spaces. Choose $`\pi`$ with density $`G^{75/77}fg/Z`$
where $`Z`$ normalizes it. By Jensen at the two vertices
$`\mathbb E_\pi\log(fg)\le (52/77)l`$. Hence

```math
\tfrac{77}5\log Z\le
 15j+\tfrac{52}5l-\tfrac{77}5r_0\le\log t(H,G).
```

Taking the supremum proves (1) by positivity and duality.
Zero entries follow by continuity.

For general probability spaces approximate $`G`$ in $`L^3`$ by
finite product partition averages. The graph densities converge
by telescoping and Hölder at each vertex. The powers $`G^{75/77}`$
converge in $`L^{77/25}`$ by Hölder continuity, and this norm of
the kernel bounds the operator norm in (1) by Hölder.

# A four-cycle comparison at rank two

Let $`H=H_0=K_{5,5}\setminus C_{10}`$, with
edges $`a_i b_j`$ when $`j-i\in\{-1,0,1\}\pmod5`$. All densities use
independent probability laws on the two vertex classes.

**Proposition.** Let $`W\ge0`$ be a finite rectangular kernel of real
rank at most two, with both degree functions one. Put
$`x=t(C_4,W)-1`$. Then

```math
t(H,W)\ge t(C_4,W)^5+x^{3/2}.
\qquad\text{(1)}
```

The conclusion also holds for bounded measurable rectangular kernels
of operator rank at most two and both degrees one. This strengthens the
Sidorenko conclusion in this rank class. It does not decide the unrestricted Sidorenko inequality for
$`H_0`$.

Peng and Wu already prove the Sidorenko inequality for this rank
class in [Theorem 3, item 4](https://doi.org/10.5281/zenodo.25018435).
The comparison above strengthens that prior conclusion by giving an
explicit lower bound in terms of the four-cycle density.

## Singular reduction and the subset polynomial

If $`x=0`$, then $`W=1`$ almost everywhere. Otherwise biregularity and
rank at most two give

```math
W=1+s f\otimes g,
 \qquad \mathbb E f=\mathbb E g=0,
 \quad\mathbb E f^2=\mathbb E g^2=1,
 \quad 0\lt s\le1,
 \quad x=s^4.
\qquad\text{(2)}
```

The upper bound on $`s`$ follows by applying Jensen twice to the
Markov operator $`W`$. Write $`a=\mathbb E f^3`$,
$`b=\mathbb E g^3`$, $`A=ab`$, and $`B=a^2+b^2`$.

Expand one factor $`1+s f(a_i)g(b_j)`$ for each of the 15 edges.
A selected edge set contributes zero if some vertex has selected
degree one. Vertices of selected degree two contribute one, and those
of degree three contribute $`a`$ or $`b`$. Direct counting gives

```math
\begin{aligned}
 t(H,W)={}&1+5s^4+15s^6+5As^7+(30+5B)s^8+60As^9\\
 &+(13+35B+15A^2)s^{10}+(95A+30AB)s^{11}\\
 &+(145A^2+5A^2B)s^{12}+75A^3s^{13}
   +15A^4s^{14}+A^5s^{15}.
\end{aligned}\qquad\text{(3)}
```

For example, the five four-cycles give $`5s^4`$. The exact
[subset checker](../code/verify_rank2_c4.py) enumerates all $`2^{15}`$
edge subsets and verifies every coefficient of (3); its output is a
finite arithmetic check of this expansion, not a substitute for the
remaining inequalities.

## Positivity of the comparison polynomial

If $`A\ge0`$, every term involving $`A`$ or $`B`$ in (3) is
nonnegative. Hence, writing $`y=1+s^4=t(C_4,W)`$,

```math
\frac{t(H,W)-y^5}{s^6}
 \ge15+20s^2+13s^4-10s^6-5s^{10}-s^{14}
 \ge14+15s^2+3s^4\ge1,
```

where $`s\le1`$ was used in the second inequality.

Suppose $`A<0`$. We claim $`t=s|A|\le1`$. After replacing both
$`f,g`$ by their negatives if needed, take $`a>0>b`$. Then
$`a\le\max f_+`$ and $`-b\le\max g_-`$, by the unit second moments.
At rows and columns attaining those maxima, $`W\ge0`$ gives
$`s(\max f_+)(\max g_-)\le1`$, proving the claim. Also
$`B\ge2|A|`$ by arithmetic-geometric mean. At fixed $`A<0`$,
the coefficient of $`B`$ in (3) is

```math
5s^8\bigl[1+s^2(7-6t+t^2)\bigr]>0.
```

Thus the desired difference is smallest when $`B=2|A|`$.
Substitute $`A=-t/s`$, $`B=2t/s`$ in (3). The result is

```math
t(H,W)-y^5\ge s^6 Q(s,t),
```

where

```math
\begin{aligned}
 Q(s,t)={}&15-5t+10ts+(20-60t+15t^2)s^2\\
 &+(70t-60t^2+10t^3)s^3\\
 &+(13-95t+145t^2-75t^3+15t^4-t^5)s^4\\
 &-10s^6-5s^{10}-s^{14}.
\end{aligned}\qquad\text{(4)}
```

For $`0\le s,t\le1`$, the polynomial $`-\partial_t Q`$ has the
following Bernstein expansion:

```math
-\partial_tQ(s,t)=\sum_{i,j=0}^4 c_{ij}
  {4\choose i}s^i(1-s)^{4-i}
  {4\choose j}t^j(1-t)^{4-j},
```

```math
(c_{ij})_{i,j=0}^4=
\begin{pmatrix}
5&5&5&5&5\\
5/2&5/2&5/2&5/2&5/2\\
10&35/4&15/2&25/4&5\\
10&55/4&65/4&35/2&35/2\\
80&30&25/2&25/2&20
\end{pmatrix}.
\qquad\text{(5)}
```

All entries are positive, so $`Q(s,t)\ge Q(s,1)`$. A direct
factorization gives

```math
\begin{aligned}
 Q(s,1)-1=(1-s)\big[&9+19s-6s^2+14s^3+16s^4+16s^5\\
 &+6(s^6+s^7+s^8+s^9)
 +(s^{10}+s^{11}+s^{12}+s^{13})\big]\ge0.
\end{aligned}
```

Indeed $`19s-6s^2\ge13s`$ on $`[0,1]`$. This proves (1).
The exact checker also verifies the rational matrix (5) and the
factorization.

For bounded measurable $`W`$, take conditional expectations on
refining finite product partitions. These kernels stay nonnegative,
biregular and rank at most two, and converge to $`W`$ in $`L^3`$.
Degree-three graph Hölder gives convergence of $`t(H,\cdot)`$, while
the four-cycle density is continuous under the same convergence.
Passing (1) to the limit proves the measurable assertion.

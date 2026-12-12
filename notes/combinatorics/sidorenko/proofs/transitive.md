# Contrast and row correlations of the five-rung transfer

Let $`H=H_0`$, with edges $`a_i b_{i+j}`$
for $`i`$ modulo five and $`j=-1,0,1`$ after cyclic relabelling.
Work on finite probability spaces with positive atom masses $`\mu,\nu`$.
Let $`W`$ be a nonnegative rectangular kernel, with both degrees one
and $`W\le C`$, and let $`x=t(C_4,W)-1`$.

**Proposition.** Suppose the group of pairs of law-preserving
permutations preserving $`W`$ is transitive on its positive entries.
Set $`z=C\sqrt x`$. Then

```math
z\le1/5\ \Longrightarrow\ t(H,W)\ge 1+4x,\qquad
 z\le1/2\ \Longrightarrow\ t(H,W)\ge 1+x.
\qquad\text{(1)}
```

Also $`t(H,W)\ge1+(5-o(1))x`$ uniformly as $`z\to0`$.

The same statements hold with $`z=C^{7/6}\sqrt x`$ if one assumes
only that the group acts transitively on the rows and transitively
on the columns. The two smallness conditions thus correspond to
$`Cx^{1/2}`$ and $`Cx^{3/7}`$, respectively. Neither is necessary
for the unrestricted inequality.

## Bounds without transitivity

Set $`U=W-1`$, and let

```math
K=UU^*,\qquad L=U^*U,\qquad
 a(u)=\mathbb E_{u'} K(u,u')^2,\qquad
 b(v)=\mathbb E_{v'} L(v,v')^2 .
```

Operator compositions use the given laws. The two means of $`a,b`$
both equal $`x=\|U\|_{S_4}^4`$ by the zero degrees of $`U`$, where
$`S_p`$ denotes the Schatten norm. Define

```math
\beta=\max_{W(u,v)>0}\mathbb E_z W(u,z)|L(v,z)|,\qquad
 D=\mathbb E_{u,v} W(u,v)a(u)b(v).
```

We claim the following bound for all such kernels, without symmetry,

```math
t(H,W)\ge (1+x)^5-
 \left[\min\{x^{1/20},3/5\}\, x^{1/5}
             +(\beta C^3 D)^{1/5}\right]^5 .
\qquad\text{(2)}
```

Use the probability law $`d\pi=W\,d\mu\,d\nu`$ on rungs. The
self-adjoint transfer $`T`$ has kernel $`W(u,v')W(u',v)`$
at $`(u,v),(u',v')`$. Its fifth trace is $`t(H,W)`$ by expansion
around the five-cycle, and its largest eigenvalue is at least
$`\langle1,T1\rangle_\pi=1+x`$.

Write $`T=P+S+B`$, where $`P`$ projects onto the constants, $`S`$
has kernel $`U(u,v')+U(u',v)`$ and $`B`$ has kernel
$`U(u,v')U(u',v)`$. The following two estimates are the key.

```math
\|B\|_{\rm op}\le\beta,\qquad \|B\|_{S_4}^4\le C^3 D .
\qquad\text{(3)}
```

For the first, take a real function $`f`$ on the rungs. Put
$`A(u,u')=\mathbb E_v W(u,v)f(u,v)U(u',v)`$.
Then

```math
\begin{aligned}
 |\langle f,B f\rangle_\pi|
 &=|\mathbb E_{u,u'} A(u,u')A(u',u)|\le\mathbb E_{u,u'} A(u,u')^2\\
 &=\mathbb E_{u,v,z}W(u,v)W(u,z)f(u,v)f(u,z)L(v,z)\\
 &\le\beta\|f\|_{L^2(\pi)}^2 .
 \end{aligned}
```

The last line uses $`2|f(u,v)f(u,z)|\le f(u,v)^2+f(u,z)^2`$.

For the second bound let $`B_0`$ have the same kernel as $`B`$ on
the product probability law $`\mu\otimes\nu`$, and let $`M`$ denote
multiplication by $`\sqrt W`$. Then $`MB_0M`$ has the eigenvalues
of $`B`$ up to extra zeros. For each unit vector $`h`$, scalar Jensen
in a spectral basis of $`B_0`$ gives

```math
|\langle h,MB_0Mh\rangle|^4
 \le\|Mh\|_2^6\langle Mh,B_0^4Mh\rangle
 \le C^3\langle h,MB_0^4Mh\rangle .
```

Sum over an orthonormal eigenbasis of $`MB_0M`$. Since
$`B_0^2=K\otimes L`$, the diagonal of the integral kernel of
$`B_0^4`$ is $`a(u)b(v)`$, which proves (3).
In particular $`\|B\|_{S_5}^5\le\beta C^3 D`$.

To conclude (2) use the single-coordinate estimate of Peng and Wu,
[10 December 2026](https://doi.org/10.5281/zenodo.25032663),
Lemma 4.1. For completeness, in a singular expansion
$`U=\sum_i s_i f_i\otimes g_i`$, put $`h_i(u,v)=f_i(u)-g_i(v)`$
and $`V=\frac12\sum_i s_i h_i\otimes h_i`$ on the rung law.
Completing squares gives $`S\ge-V`$ in operator order.
The $`h_i`$ are orthogonal with squared norms $`2(1-s_i)`$ since
$`\mathbb E_\pi f_i(u)g_j(v)=s_i1_{\{i=j\}}`$ for nonzero
singular values. Consequently

```math
\|V\|_{S_5}^5=\sum_i s_i^5(1-s_i)^5
 \le x\min\{x^{1/4},5^5/6^6\}
 \le x\min\{x^{1/4},(3/5)^5\}.
```

Here $`s_i\le x^{1/4}`$ and $`s_i\le1`$ by the degree conditions,
and the second bound uses the maximum of $`s(1-s)^5`$ on $`[0,1]`$.
Since $`-T\le V+|B|`$, the min–max principle and the Schatten
triangle inequality bound the $`\ell^5`$ norm of all negative
eigenvalue magnitudes of $`T`$ by $`\|V\|_{S_5}+\|B\|_{S_5}`$.
Using the lower bound for the largest eigenvalue proves (2).

## Transitive cases

Transitivity on positive entries implies transitivity on each side
because both degrees are one. Under transitivity on both sides,
$`a=b=x`$ as functions on their respective spaces. Hence $`D=x^2`$,
and Cauchy–Schwarz gives $`\beta\le\sqrt{Cx}`$.
If the positive entries are a single orbit, the maximum defining
$`\beta`$ equals its average under $`\pi`$. Then

```math
\beta=\mathbb E_{v,z}(1+L(v,z))|L(v,z)|
 \le\sqrt{x(1+x)} .
```

Thus with the respective choices of $`z`$ in the proposition,
$`\beta C^3 D\le x z^3\sqrt{1+x}`$. As $`x\le z^2`$, this gives
the asymptotic claim by (2). For $`z\le1/5`$,
$`(z^3\sqrt{1+z^2})^{1/5}\le2/5`$. For $`z\le1/2`$ the same
expression is at most $`7/10`$, and
$`(3/5+7/10)^5<4`$. Substituting in (2) proves (1).

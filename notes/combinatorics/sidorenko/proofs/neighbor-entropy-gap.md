# A realized gap in the neighbor entropy bounds

For $`H_0`$, let $`W`$ be a mean-one
biregular kernel and put

```math
r=\mathbb EW\log W,\quad
 D_k(y_1,\ldots,y_k)=\mathbb E_x\prod_{i=1}^kW(x,y_i),
 \quad m_k=\mathbb E D_k\log D_k .
```

The [three-neighbor inequality](three-neighbor-entropy.md)
gives $`\log t(H,W)\ge\max\{4m_2-m_3,4m_3-2r\}`$.

**Proposition.** For every fixed $`1/3<\alpha<2/5`$ there is a
sequence of finite binary biregular Cayley hosts, normalized to
mean-one kernels $`W_n`$ on $`\mathbb Z_n^2`$ for primes $`n`$,
such that

```math
r_n=(\alpha+o(1))\log n,\qquad m_{2,n}=o(1),\qquad
 m_{3,n}=(3\alpha-1+o(1))\log n.\qquad\text{(1)}
```

Hence $`4m_{2,n}<m_{3,n}<r_n/2`$ eventually. Both sufficient
conditions from the displayed entropy bound fail in this class;
this does not give a Sidorenko counterexample.

## Proof

Set $`\theta=n^{-\alpha}`$ and include each element of
$`\mathbb Z_n`$ independently in $`A`$ with probability
$`\theta`$. Write $`d=|A|`$, $`q=d/n`$, and, when $`d>0`$,

```math
W_A(x,y)=q^{-1}\mathbf1_{\{x+y\in A\}}.
```

Every row and column has degree one under the uniform laws.
Binomial concentration gives $`d=(1+o(1))n\theta`$ with
probability tending to one, so $`r=\log(1/q)`$ has the first
asymptotic in (1).

For nontrivial characters $`\chi`$, let
$`F_\chi=\sum_{a\in A}\chi(a)  =\sum_a(\mathbf1_A(a)-\theta)\chi(a)`$.
Independence and centering imply
$`\mathbb E|F_\chi|^4\le C((n\theta)^2+n\theta)`$:
in the fourth-power expansion each surviving index occurs at
least twice. The singular values of $`W_A`$ are
$`|F_\chi|/d`$; the trivial one is one. On
$`d\ge n\theta/2`$ this yields

```math
\mathbb E_A[(t(C_4,W_A)-1)\mathbf1_{\{d\ge n\theta/2\}}]
 \le C'\frac{n}{(n\theta)^2}
 =O(n^{2\alpha-1})=o(1).\qquad\text{(2)}
```

Jensen under the probability law with density $`D_2`$ gives
$`m_2\le\log\mathbb E D_2^2=\log t(C_4,W_A)`$;
thus $`m_2=o(1)`$ in probability.

For $`m_3`$, sample a latent row, then three independent
neighbors. Translation lets the latent row be zero, so
$`Y_1,Y_2,Y_3`$ are iid uniform in $`A`$. Let $`C_3`$
count rows $`z`$ for which all $`z+Y_i`$ belong to $`A`$.
Then $`C_3\ge1`$ and

```math
D_3(Y_1,Y_2,Y_3)=\frac{C_3}{nq^3},\qquad
 m_3=\log\frac1{nq^3}+\mathbb E_{\rm latent}\log C_3.
```

On $`d\ge n\theta/2`$, a repeated $`Y_i`$ has
probability at most $`3/d`$. For three distinct values and
$`z\ne0`$, let $`h`$ be the overlap of their set with its
translate by $`z`$. Since $`n>3`$ is prime, $`h\le2`$.
The numbers of ordered $`(Y_1,Y_2,Y_3,z)`$ with
$`h=0,1,2`$ are respectively $`O(n^4),O(n^3),O(n^2)`$;
each overlap imposes a distinct translation equation, while
three would give $`3z=0`$. Membership of all required points
has probability $`\theta^{6-h}`$. Dividing by
$`d^3\ge(n\theta/2)^3`$ and taking a union bound gives

```math
\mathbb E_A[\Pr(C_3>1\mid A)
 \mathbf1_{\{d\ge n\theta/2\}}]
 \le C''\left((n\theta)^{-1}+n\theta^3+
               \theta^2+\theta/n\right)=o(1).\qquad\text{(3)}
```

As $`C_3\le n`$, (3) implies
$`\mathbb E_{\rm latent}\log C_3=o(\log n)`$
in probability. Hence
$`m_3=(3\alpha-1+o(1))\log n`$.
Choose a deterministic $`A_n`$ in the joint high-probability
events from (2), (3), and binomial concentration. This proves (1).

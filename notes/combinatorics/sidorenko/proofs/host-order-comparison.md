# Comparing the orders guaranteed by two Sidorenko constructions

For [the minimum-order question](../README.md#exact-minimum), the pattern $`H`$ has
12 vertices here and 35 in [OAI26](../REFERENCES.md). A separate question
concerns the **host** $`G`$ in which one counts copies of the pattern.

The [explicit regular simple host in the paper](../paper/paper.pdf) for our
12-vertex pattern has order

```math
n_{\rm reg}=2^{2477797}(1+2^{1024}+2^{1152})^2<2^{2480102}.
```

Indeed, insert $`T=2^{128}`$ and $`q=2^{13000}`$ into the
[order of the rational matrix in the paper](../paper/paper.pdf), then multiply
by $`2^{5\cdot183551}`$. The factor $`1+2^{1024}+2^{1152}`$ is less than
$`2^{1152}(1+1/4)`$.

OpenAI's [paper](https://github.com/openai/math/blob//preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026/paper.pdf)
proves existence by sampling. With its choice of dimension in the proof
of Proposition 7.7 (p. 47), **every order allowed by the sufficient
inequality (3.29) exceeds $`2^{3000000}`$**. We give the calculation
below. This compares two guarantees for different patterns. It gives
no lower bound on the smallest host for either pattern. In particular
a random sample below the stated cutoff may succeed.

## The rank restriction

Use the notation of OAI26, §§3.1–3.5. The matrix size is $`D=2r>1641`$
and the field order $`q`$ is an odd prime. Let $`p`$ be the probability
that a uniform symmetric $`2r`$ by $`2r`$ matrix has rank $`r`$. Put
$`b(r)=r(r+1)/2`$. Then

```math
p\le 2q^{-b(r)}.
```

In fact its radical must contain an $`r`$-space. For each fixed such
space the symmetric forms vanishing on it in either argument are
exactly the forms on the quotient, of which there are $`q^{b(r)}`$.
Counting ordered bases gives at most

```math
\frac{q^{2r^2}}{\prod_{i=0}^{r-1}(q^r-q^i)}
=\frac{q^{r^2}}{\prod_{j=1}^r(1-q^{-j})}
\le 2q^{r^2}
```

choices of the space, since $`\sum_{j=1}^r q^{-j}<1/2`$.
Divide the resulting count by $`q^{b(2r)}`$.

## An upper bound on the sampling gap

Write $`W`$ for the rectangular mean-one kernel after thinning and
dilution in OAI26. For each fixed pair of types, write $`W=c+R`$,
where $`c`$ is the probability of the empty activation and $`R\ge0`$.
Equation (3.6) gives conditional mean one, so $`\mathbb E R=1-c`$.
At an incident pair, both nonempty activation branches include the
same six coordinates $`\Gamma_\kappa`$ by (3.12) and the law on p. 12.
On each of these coordinates, (3.1) requires rank $`r`$ of the matrix
difference. These six differences are independent and uniform. Thinning
in (3.20) and the extra type in §3.5 only add empty activations.
Consequently $`\Pr(R>0)\le p^6`$ at every type pair, including those
where $`R=0`$ identically.

Set $`M=\max W\ge1`$. We have $`1-c\le Mp^6`$ conditionally on any pair,
so $`W\ge\max(0,1-Mp^6)`$ everywhere. The symmetric kernel $`V`$ in
(3.28) has maximum $`M^2`$, since both factors can attain $`M`$ together.
Every integrand for $`t(H,V)`$ is a product of 132 values of $`W`$.
Hence $`1-t(H,V)\le132Mp^6`$ by Bernoulli's inequality when $`Mp^6\le1`$,
and trivially otherwise. For the scaled kernel $`U=V/M^2`$ of Proposition
3.5, with mean $`\mu=M^{-2}`$, this gives

```math
0<\Delta=\mu^{66}-t(H,U)=M^{-132}(1-t(H,V))\le132p^6 .
```

The sampling lemma (OAI26, Lemma 3.6, p. 16) asks for

```math
n>\frac{595+66\mu^{66}}{\Delta}
\ge\frac{595}{132p^6}>p^{-6}.
```

Since $`r\ge821`$, we have $`b(r)\ge337431`$. Using $`q\ge3>2^{3/2}`$ yields

```math
p^{-6}\ge 2^{-6}3^{6\cdot337431}>2^{3036873}.
```

This bound on the sufficient cutoff holds without evaluating the type
priors, thinning factors or the large-prime threshold.

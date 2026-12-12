# Quantitative bounded-cubic estimate for $`H_0`$

Use the notation, graph and degree-one hypotheses of the cubic proof
(C, mathematical source at )
and the bounded-cubic proof (B, ).
All implicit constants here are absolute.

**Proposition.** Put $`x=\epsilon^4=t(C_4,W)-1`$, $`q=\epsilon^{1/31}=x^{1/124}`$.
If $`\mathbb E W^3\le M,\ 0<q\le1/2,\ Mq\le1`$, then

```math
t(H,W)\ge1+(5-O(Mq))x .
```

It suffices to prove this on finite spaces with $`t(H,W)\le1+5x`$.
Conditional expectations on finite product partitions approaching $`W`$
in $`L^3`$ preserve degrees, decrease the moment and do not increase
$`\epsilon`$ by compression in $`S_4`$. Both densities converge as in C.
The case $`x=0`$ has $`W=1`$ almost everywhere.

## Quantitative removal of concentration

Use the square entropy inequality for $`H`$. For any nonnegative $`G`$
on finite probability spaces it gives

```math
\|G\|_{S_4}^4\le(\mathbb E G)(\mathbb E G^3)^{2/7}\,t(H,G)^{1/7}.\qquad\text{(1)}
```

Cut $`V=W1_{\{W\le\epsilon^{-7/5}\}}`$.
The deleted mass is at most $`M\epsilon^{14/5}`$, so (C2) gives
$`\|V-1\|_{S_4}=O(\epsilon)`$ because $`M\le\epsilon^{-1/31}`$.
On the law $`V\,d\mu d\nu`$, let $`T`$ be the rung operator of B and
$`J`$ the constant-one kernel. As in B,

```math
\|T-J\|_{S_4}\le 2\|V-1\|_{S_4}+\epsilon^{-7/5}\|V-1\|_{S_4}^2
 =O(\epsilon^{3/5}).
```

The largest eigenvalue is at least $`t(C_4,V)/\mathbb E V\ge(\mathbb E V)^3`$
by the constant Rayleigh quotient and Jensen. For an orthonormal family
of negative eigenvectors $`f_i`$ with eigenvalues $`\lambda_i`$,

```math
\sum_i|\lambda_i|^5\le\sum_i|\langle f_i,(T-J)f_i\rangle|^5
 \le\mathrm{tr}|T-J|^5=O(\epsilon^3)
```

by $`J\ge0`$ as an operator and scalar Jensen in an eigenbasis.
Hence $`t(H,V)=\mathrm{tr}T^5\ge1-O(M\epsilon^{14/5})`$.

Put $`\sigma=M\epsilon^{1/5},\ \rho=Mq^6`$.
In particular $`\sigma(1+\log(4/\epsilon^2))^2=O(\rho)`$.
For $`c\ge\epsilon^{3/5}`$ set $`G_c=W1_{\{W>c/\epsilon^2\}}`$.
Then $`V+G_c\le W`$, so $`t(H,G_c)=O(M\epsilon^{14/5})`$.
Using $`\mathbb E G_c\le M\epsilon^4/c^2`$ in (1) gives

```math
\|G_c\|_{S_4}^2\lesssim \epsilon^2 M^{5/7}\epsilon^{1/5}/c
 \le\epsilon^2\sigma/c.\qquad\text{(2)}
```

## Triple and slice estimates

In the proof of (C3) take the positive truncation of $`U`$ at
$`\sqrt M/\epsilon`$, so its upper tail has mean at most $`\epsilon^2`$.
Both parts have $`S_4`$ norm $`O(\epsilon)`$, and the bounded part has
row inner products of magnitude $`O(\sqrt M/\epsilon)`$.
Also the weight $`X`$ in (C4) has $`L^3`$ norm $`O(M)`$. Thus

```math
\|N\|_2\lesssim M^{1/4}\epsilon^{3/2},\qquad \mathbb E N^3\lesssim Mx.\qquad\text{(3)}
```

Split $`U=U_0+G_c`$, $`c=Mq^3`$. Both parts have $`S_4`$ norm
$`O(\epsilon)`$ by (2), and $`|U_0|\le c/\epsilon^2`$.
The three terms of $`K=UU^*`$ involving $`U_0`$ each have third
absolute moment $`O(c\epsilon^2)`$ as in B. The last has $`L^2`$ norm
$`O(\epsilon^2\rho/c)`$ by (2), and squared $`L^4`$ norm at most $`M`$
by row Cauchy–Schwarz and $`\mathbb E G_c^3\le M`$.
Since $`M\rho/c=Mq^3`$, this proves

```math
\|B\|_2^2=\mathbb E K^3\lesssim Mq^3\epsilon^2,\qquad
 \|P\|_2\lesssim \sqrt M q^{3/2}\epsilon .\qquad\text{(4)}
```

Write $`Z_y=\|L_y\|_2`$. If $`s\ge\sqrt\rho`$, split again with
$`c=s^2/8\ge\epsilon^{3/5}`$. The $`U^*U_0`$ column has norm at most
$`\sqrt{2c}=s/2`$, while $`\|U^*G_c\|_{S_2}^2\lesssim x\rho/c`$.
Thus $`\Pr(Z_y>s)\lesssim x\rho/s^4`$. Integrating above $`\sqrt\rho`$
and using $`\mathbb E Z_y^2=x`$ below gives

```math
\mathbb E Z_y^3\lesssim x\sqrt\rho\le Mq^3 x.\qquad\text{(5)}
```

Here is a direct estimate for the slice in (B4).
For a nonnegative kernel $`J\le W`$, put
$`a(u)=\mathbb E_v K(u,v)^2`$, so $`\mathbb E a=x`$.
For fixed $`y`$, write $`j(u)=J(u,y)`$ and
$`b=\int j^{3/2}\sqrt a`$.
Split $`j`$ into two parts on $`ja>b^{2/3}`$ and $`ja\le b^{2/3}`$.
For the first part, the kernel $`L^1`$ norm of $`U^*M_{j_{\rm high}}U`$
is at most $`4\int j_{\rm high}\le4b^{2/3}`$ by the row bound.
For the second, arithmetic-geometric mean gives

```math
\|U^*M_{j_{\rm low}}U\|_{S_2}^2
 =\int j_{\rm low}(u)j_{\rm low}(v)K(u,v)^2\,d\mu(u)d\mu(v)
 \le \int j_{\rm low}^2 a \le b^{4/3}.
```

Both bounds hold also for $`b=0`$. Consequently, with pointwise power
$`J^{3/2}`$,

```math
\mathbb E_y\|U^*M_{J(\cdot,y)}U\|_1^3
 \le125\mathbb E_y b^2
 \le125x\|J^{3/2}\|_{\rm op}^2.
```

Use this for $`J=W1_{\{\epsilon^{-1/2}<W\le\epsilon^{-3}\}}`$.
In any band $`s<W\le2s`$, the corresponding part of $`J^{3/2}`$
has operator norm at most $`\sqrt{2s}\|W1_{\{W>s\}}\|_{S_4}`$
by positivity. For $`s\le\epsilon^{-7/5}`$ this is
$`O(\epsilon\sqrt{s}+\sqrt{M/s})`$ by (C2); above this height
it is $`O(\sqrt{\sigma})`$ by (2). Summing the bands with
$`s=2^i\epsilon^{-1/2}<\epsilon^{-3}`$, $`i\ge0`$, gives

```math
\|J^{3/2}\|_{\rm op}
 \lesssim \epsilon^{3/10}+\sqrt M\,\epsilon^{1/4}
 +(1+|\log\epsilon|)\sqrt\sigma
 \lesssim\sqrt{\rho}.
```

The multiplier below this middle range costs at most
$`\epsilon^{-1/2}\epsilon^2`$ in slice $`L^1`$ by Schatten Hölder.
Above the range the slice norm is at most four times the corresponding
column mass. This mass is at most one and has expectation at most
$`M\epsilon^6`$. Hence

```math
\mathbb E_y\|F_y\|_1^3\lesssim
 x\rho+\epsilon^{9/2}+M\epsilon^6\lesssim M q^6 x .
```

For $`N_y`$, first consider $`\min(N_y,|F_y|)`$. Its integrated
third power of the $`L^2`$ norm is bounded by
$`O((Mq^6 x)^{1/4}(Mx)^{3/4})=O(Mq^{3/2}x)`$ by the interpolation
in (C5) and (3). By (C6) the remainder is bounded by
$`1\otimes |L_y|+|L_y|\otimes1`$, so (5) gives

```math
\mathbb E_y\big(\|N_y\|_2^3+\|n_y\|_2^3+\|p_y\|_2^3\big)
 \lesssim Mq^{3/2}x.\qquad\text{(6)}
```

## Weighted estimates and completion

In the proof of (B5) take $`k=q`$,
$`r(y)=\mathbb E_u W(u,y)^3`$,
$`h(y)=\max(k/\epsilon,\epsilon^{-2/3}r(y)^{1/3})`$.
The part with $`W\le h(y)`$ and the first terms of (B7) above this cutoff
cost at most a constant times

```math
x\left(k\sqrt M + M^{1/3}(Mq^{3/2})^{2/3}\right)\lesssim Mq x
```

by (3) and (6). For the remaining estimates above $`h`$, put
$`v=\epsilon^2 W`$, and split into three ranges.

* For $`v>q^4`$, (2) and (3) bound the second term of (B7) by
  $`O(x\sqrt{M\rho/q^4})=O(Mq x)`$.
* For $`q^5<v\le q^4`$, split $`n`$ at $`\lambda=q^3`$.
  The multiplier has $`S_4`$ norm $`O(\epsilon\sqrt{\rho/q^5})`$
  by (2). Thus for the low part the second term of (B7) costs at
  most $`O(x\sqrt{M\lambda\rho/q^5})=O(Mq^2x)`$.
  The high part costs $`O(Mx q^4/\lambda)=O(Mq x)`$ by the cap
  and (3).
* For $`v\le q^5`$, split $`n`$ at $`\lambda=q^4`$.
  The multiplier has $`S_4`$ norm $`O(\epsilon\sqrt M/k)`$ by
  (C2) since $`W>h`$. For the low part the second term of
  (B7) costs $`O(M\sqrt\lambda\,x/k)`$, and the high part costs
  $`O(Mx q^5/\lambda)`$ by the cap and (3).

Combining gives $`\int WA^2\lesssim Mq x`$.
For $`\int WA(UL)`$ cut at $`W=q/\epsilon^2`$. Pairing in $`L^2`$
below this height and in $`S_4,S_{4/3}`$ above as in B costs at most

```math
O\big((\sqrt{q Mq}+\sqrt{\rho/q})x\big)=O(Mq x).
```

Finally in (B8) take $`c=q^{3/2}`$, $`\gamma=q^4`$. Then
$`\mu(I)\le 2Mx/c^2`$, and (2) gives

```math
\|1_I U\|_{S_4}^2\lesssim
 \epsilon^2(\rho/\gamma+M\gamma/c^2+M\epsilon^2/c^2)
 \lesssim Mq\epsilon^2.
```

The exceptional pairs therefore cost $`O(Mq x)`$. Outside $`I`$ the
inner absolute value is $`O(M^{1/3}c^{2/3})=O(Mq)`$ by (3).

In (C8), the consecutive terms use (5), (6) and the two weighted
integrals above. For nonconsecutive terms, the two-factor estimates
and the replacements $`P\to B`$ cost
$`O(M\,\epsilon^3 q^{3/2}\epsilon)=O(Mq x)`$ by (3), (4),
$`\|P-B\|_2\le\|N\|_2+3\epsilon^2`$, and the corresponding bounds on
$`n,p`$. The final term uses (B8) as estimated above. This proves
the proposition.

## Dependencies

The concentration inequality uses the [global four-cycle entropy bound](four-cycle-entropy.md). The C- and B-numbered estimates refer to the [cubic-moment neighbourhood](cubic-moment-local.md) and [bounded-third-moment extension](bounded-cubic-moment.md).

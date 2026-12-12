# Low observations under the divided power

Work on one lifted row group $`Y`$ with the Teichmüller parameters $`t_j`$,
weights $`w_j`$ and chart coordinates $`X_j`$ of [the graded calculation](graded-derivatives.md). Put
$`N_j=\operatorname{ord} X_j`$, using the order of its cyclic factor.
Here $`q=p^2`$ and $`p`$ is sufficiently large. Let $`z`$ be a mass-zero
$`O=\mathbb Z_p`$ measure on $`Y`$ with the field and precision-two matches
of [the graded calculation](graded-derivatives.md), and the extra condition that low polynomials of
degree through $`100p`$ in the lifted ambient low digits have zero
expectation modulo $`p^3`$.

**Lemma.** For $`D(z)=(z^p-\Psi z)/p`$ we have

1. All its coefficients at $`t^\alpha`$ with $`|\alpha|<2q-p`$ vanish
   modulo $`p`$, where $`|\alpha|=\sum w_j\alpha_j`$.
2. Its coefficients of grade $`q`$ with $`\alpha_j<N_j/p`$ for every $`j`$
   vanish modulo $`p^2`$.
3. Every integral polynomial of weight at most $`20q`$ in lifted
   chart digits of weights one and $`p`$ only has expectation zero under
   $`D(z)`$ modulo $`p^2`$.

The last assertion includes polynomials on the original ambient
letters of weight at most $`10q`$ modulo $`p^2`$. The passage to lifted
chart digits adds at most $`q-p`$, since taking a $`p`$th power lifts a
field digit, and at most one $`p`$ correction contributes.

## Formal coefficients

Let $`Z(t)`$ be the integral formal lift of $`z`$ as in [the graded calculation](graded-derivatives.md),
with coefficients $`z_\beta`$. Each of these is paired by a linear
combination over $`O`$ of products $`\prod_j\binom{X_j}{b_j}`$ for
$`b_j\le\beta_j`$, using the chosen nonnegative representatives.
We use three estimates.

* If $`|\beta|\le 5p`$, then $`z_\beta=0\bmod p`$. Indeed apply Lucas
  on the chosen digits. Only digits of weight one or $`p`$ occur, each
  available among the field readings or as a low linear form.
* If $`|\beta|\le 2p`$ and $`\beta_j<N_j/p`$ for all $`j`$, then
  $`z_\beta=0\bmod p^2`$. This is precisely the Hasse multiplier
  calculation in the divided product part of [the graded calculation](graded-derivatives.md).
  The principal terms have weight at most $`2p`$ on ambient first
  and second digits. Errors times $`p`$ have at most one extra letter
  at weight $`q-p`$ beyond the bound.
* If $`|\beta|\le p`$ and $`\beta_j<N_j/p^2`$ for all $`j`$, then
  $`z_\beta=0\bmod p^3`$. Only pivots occur and $`b_j<p`$, so the
  binomial polynomials have unit denominators. Expand
  $`X_j=[u_j]+p[v_j]+p^2[t_j]`$ in the actual cyclic digits, using
  $`t_j`$ here also for the third digit. The terms without explicit $`p`$
  use the extra low condition. One middle digit uses the precision-two
  match at weight at most $`2p-1`$. Two middle digits or a single
  third digit use the field match at weight at most $`q+p`$.

Use formal series before substitution in the group ring. Write
$`\Theta_j=(\Psi t_j-t_j^p)/p`$ as in [the graded calculation](graded-derivatives.md). It has zero
constant term. Ordinary substitution gives the expansion

```math
D(z)=Q(Z)-\sum_j\Theta_j(\partial_j Z)(t^p)
        -p\sum_{\sum a_j=2}\Theta^a(\partial^{[a]} Z)(t^p)
                                              \pmod{p^2}.        \tag{2}
```

For field coefficients one simply truncates at each $`N_j`$. For
precision two, truncation is valid for the coefficients under
consideration in assertion 2. Indeed $`t_j^{N_j}`$ is $`p`$ times a
linear combination of $`t_j^b`$ with $`b\ge N_j/p`$ modulo $`p^2`$.
For $`T=[g]-1`$ this follows from the binomial coefficients of
$`(1+T)^{N_j}`$, since the only intermediate indices of valuation
one are positive multiples of $`N_j/p`$. Apply the integral formal
change of parameter and its inverse. Any further reduction in a
term divisible by $`p`$ is just truncation.
For a mixed term of $`Q(Z)`$ and $`|\alpha|<2q-p`$, at least two of the
$`p`$ factors have weights at most $`5p`$, so it vanishes even modulo $`p^2`$.
For a pure term $`\alpha=p\beta`$ the coefficient
$`(z_\beta^p-z_\beta)/p`$ vanishes modulo $`p`$ by the second estimate
above, and modulo $`p^2`$ under the additional conditions of assertion 2
by the third estimate.

In the linear-derivative terms any $`z_\beta`$ that occurs has
$`|\beta|\le|\alpha|/p+p\le 3p`$ and vanishes modulo $`p`$. Under
assertion 2 we have $`|\beta|\le2p`$ and $`\beta_j<N_j/p`$ throughout.
Indeed in the term indexed by $`j`$,
$`p(\beta-e_j)\le\alpha`$ componentwise, and $`t_j`$ divides $`\Theta_j`$.
Thus $`N_j>p`$ and $`\beta_j<N_j/p^2+1\le N_j/p`$. Use the second
estimate. In the last sum of (2), $`|\beta|\le 3p`$ suffices since
only assertion 2 needs it, with the explicit factor $`p`$ in front.
This proves assertions 1 and 2.

## Polynomials with no third digit

For assertion 3 let $`F`$ be a displayed polynomial. We evaluate $`F`$ on
$`z^{*p}`$ and on $`\Psi z`$ modulo $`p^3`$. At a sum of $`p`$ inputs each
digit of weight one or $`p`$ has field degree at most its weight, by
the ordinary character calculation, also after changing to Teichmüller
digits. For a polynomial lift $`B`$ of such a formula the Teichmüller
representative modulo $`p^3`$ is

```math
F_3(B)=(1-p)B^p+pB^{2p-1}.
```

It equals $`B`$ plus $`p`$ times a reduced polynomial of degree at most
$`2p`$ times the digit weight, by interpolation. In each product
there are at most two such corrections. Thus the lifted sum
formula for $`F`$ modulo $`p^3`$ has total weight at most $`24q`$.
In every monomial at least three slots have weight at most $`100p`$.
Each of these integrates to zero modulo $`p`$ under $`z`$ by the field
match, since the digits of weight one and $`p`$ are readings or low
linear forms. This proves the vanishing for $`z^{*p}`$.
At $`p`$ times one input every first digit vanishes, and a surviving
chart digit is the first digit of an ordinary chart coordinate.
The resulting product uses at most $`20p`$ lifted low linear forms.
Substitute their $`F_3`$ expressions from the ambient low digits,
adding at most $`4p`$ degrees for the two corrections. The extra low
condition kills this expectation modulo $`p^3`$. Division proves 3.

## Availability of the extra low condition

Add this condition to [mixed interpolation](mixed-interpolation.md). For the mixed
relation there is now a term $`L+pF+p^2G`$ vanishing modulo $`p^3`$
on the lifted solution subgroup S, with $`L`$ a low polynomial of
degree at most $`100p`$, $`F`$ the previous integral test and $`G`$ the
previous field test. Use the low linear retraction at precision
three of [mixed interpolation](mixed-interpolation.md#the-balanced-step). The substitution is valid in expectation
by three activations on low equations, with the width allowance
changed by an absolute constant times $`r+p`$. The resulting low
polynomial has ordinary degree at most $`104p`$ and is everywhere
divisible by $`p`$, since its low arguments lie on the low image and
the original relation holds there modulo $`p`$. Reduce and divide
coefficientwise. The resulting term belongs to the class of $`F`$ for
large $`p`$, so the previous simultaneous argument applies to the
relation divided by $`p`$. Smith duality gives all observations together.

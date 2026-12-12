# Height one with finite cyclic coefficients

Use the addition and singleton template, with any further subgroup
cosets of arity at most $`r\ge3`$, on a finite abelian group of
exponent $`P=p^a`$, $`a\ge2`$. Take mass $`p`$ in $`\mathbb Z/p^e\mathbb Z`$
with $`2\le e\le a`$. Write

```math
d=\lceil r/2\rceil,\quad F=p^{a-e},\quad J=pF,\quad
 E=p^{a-1},\quad H=(p-1)E,\quad
 M=p^{a-\lfloor e/2\rfloor}+p^{a-\lceil e/2\rceil}.
```


**Theorem.** Write $`r+t`$ for the exact pointed width.


```math
t=\begin{cases}
 \min\{\max(J,d+F)-1,\ \max(M-1,d),\ H+J-1\},&e=2,3,\\
 \min\{\max(J,d+F)-1,\ \max(M-1,d),\ H\},&e\ge4.
 \end{cases}
```


The upper bounds use only locally legal compatible tables. The
[case $`e>a`$](#coefficient-precision-above-a) and coefficients
without $`p`$-torsion are treated at the end.

## Upper bounds

Use the residuals and pairing $`L`$ of [the cyclic coefficient argument](pointed-torsion-all.md).
Take the constant $`C=E`$ by scaling the original detecting character
so the detected value is $`E`$ modulo $`P`$, and adding a constant
multiple of $`P`$ if needed. The bound $`\max(J,d+F)-1`$ was proved
there for height one. Define

```math
U_s=\binom E s,\qquad X_s=\sum_i\binom{Q_i}s,\qquad
      R_s=U_s-X_s.
```

The last difference expands into products with at least two
positive groups of total multiplicity $`s`$. As usual each group of
size $`l`$ costs at most $`l`$ before using its row. On its row, for
$`l\le E`$, its valuation is at least $`a-\lfloor\log_p l\rfloor`$
by the binomial formula for $`Q_i=P B_i`$. A product paired using
one positive group on its row therefore requires external budget
at most the total multiplicity minus one. The same rule applies
in the presence of an extra tester after adding its cost.

For $`s=J`$ a group on its row satisfies

```math
\binom{Q_i}J\equiv\binom P J B_i\pmod{p^e},
```

since all smaller positive indices supply valuation at least $`e`$.
The coefficient has valuation $`e-1`$. At $`s=E`$ the corresponding
identity holds modulo $`p^4`$ with scalar valuation one, since two
smaller positive indices supply valuation at least four.

For every $`e`$ we can also use budget $`H+J-1`$. Pair
$`U_E^{p-1}U_J`$. Replace the first power by $`X_E^{p-1}`$,
since every error has an $`R_E`$ factor besides the scalar $`U_J`$.
Then replace $`U_J`$ by $`X_J`$, since the $`R_J`$ terms cost at
most $`H+J`$ before processing. On each $`J`$ row we may substitute

```math
\binom{Q_i}J\equiv
       \frac{\binom P J}{\binom P E}\binom{Q_i}E
                                                     \pmod{p^e}.
```

Here the scalar has valuation $`e-2`$ and the other $`p-1`$ factors
cost at most $`H`$. Finally $`L(X_E^p)`$ is divisible by $`p^2`$
at budget $`H`$. Indeed each mixed multinomial coefficient contributes
one power, and any one row contributes another. The unmixed terms
are divisible by $`p^p`$ on their rows. Again the original pairing
had valuation $`e-1`$, a contradiction.

### A smaller saturation bound for $`e\ge4`$

Reduce the coefficients modulo $`p^4`$ and write $`D=E/p`$. Use
budget $`H`$. The scalar pairing of $`U_E^{p-2}U_D^2`$ has valuation
three. Replace $`U_E^{p-2}`$ by $`X_E^{p-2}`$ as before, since $`U_D^2`$
has valuation two. We claim that $`U_D^2`$ may now be replaced by
$`X_D^2`$. In fact $`U_D R_D`$ with the other testers vanishes by
$`v_p(U_D)=1`$ and the smaller indices at $`D`$, which have valuation
at least three on their rows. It remains to check $`R_D^2`$.

At $`p=2`$ mixed products of two distinct terms of $`R_D`$ acquire
a factor of two, and every square has a repeated group usable on
its row for at least six powers. The scope is at most $`2D=H`$.
For $`p\ge3`$, in one term of $`R_D`$ choose a positive group
$`f=\binom{Q_i}l`$ of size $`l\le D/2`$. Write

```math
f=f^p+p\,\frac{f-f^p}p .
```

The first term gives at least $`3p`$ powers on its row. The quotient
in the second is an integer-valued polynomial of degree at most
$`pl`$ in $`Q_i`$, hence has cost at most $`pl`$. Use a group of the
other $`R_D`$ on its row for three further powers. This fits since

```math
(p-2)E+2D+(p-1)l\le(p-1)E=H .
```

This proves the claim.

Each $`D`$ group can now be replaced on its row by
$`\binom{Q_i}E`$ times $`\binom P D/\binom P E`$, of valuation one.
The other factors cost at most $`H`$ throughout, and the previously
proved divisibility of $`L(X_E^p)`$ gives the contradiction.

### A second bound by balanced products

We prove the upper bound $`\max(M-1,d)`$ for every $`2\le e\le a`$.
Write

```math
x=p^{a-\lfloor e/2\rfloor},\qquad
     y=p^{a-\lceil e/2\rceil},\qquad M=x+y .
```

Thus $`x=y`$ or $`x=py`$. For positive $`l<P`$ define

```math
\rho(l)=a-v_p(l), \qquad
       b_l=p^{-\rho(l)}\binom P l,\qquad
       F_l(i)=b_l^{-1}\binom{Q_i}l .
```

The $`b_l`$ are units at $`p`$. Whenever $`u+v\le M`$ the two positive
indices satisfy $`\rho(u)+\rho(v)\ge e`$, with strict inequality
for $`u+v<M`$. Indeed the smallest sum of powers with a prescribed
sum of exponents is attained by balancing those exponents, and
$`p^{v_p(u)}\le u`$. In particular, for $`1\le l<M\le P`$, the
row expansion used above gives

```math
F_l(i)=p^{\rho(l)}B_i\pmod{p^e}
                           \quad\text{on row }i.                 \tag{1}
```

Every term involving at least two positive parts has disappeared.

We will use products of $`n\ge2`$ factors $`F_{l_i}(i)`$ at total cost
$`\sum_i l_i\le M`$. Repeated rows give zero after pairing by (1)
since the other factors cost at most $`M-1`$. For distinct rows and
fixed indices use the following operations inside a pairing.

* Replace any index $`l`$ by $`p^{v_p(l)}`$, without changing its
  pairing by (1), so all indices may be taken to be powers of $`p`$.
* Permute two indices $`u\le v`$ freely. Indeed both pairings are
  $`(v/u)`$ times the pairing with indices $`(v,v)`$ by (1) on the
  smaller index. The intermediate expression fits since we can
  read one factor on its row, retaining the rest at cost at most
  $`M-1`$. In general all such different representations of the
  same function give identical pairings, since compatible tables
  extend to an unrestricted signed table on the full product by
  the usual tensor basis.
* If $`p^2u\le v`$ replace $`(u,v)`$ by $`(pu,v/p)`$. The two pairings
  are both $`p`$ times the one with indices $`(pu,v)`$ by the same
  argument, and the new total cost does not increase.
* If an index $`u`$ can be increased to $`pu`$ within the cost bound,
  extract a factor $`p`$ and make the increase, again by (1).

Consequently there is a canonical choice of indices for each
$`n=2,\dots,M`$, minimizing $`\sum\rho(l_i)`$. Take $`\ell`$ the largest
power of $`p`$ at most $`M/n`$, and use $`n`$ copies of $`\ell`$, raising
as many of them to $`p\ell`$ as the bound $`M`$ allows. Indeed the
third operation balances any list at fixed sum of exponents by
repeatedly decreasing the sum of their squares. The fourth operation
on a smallest index now preserves balance until the stated list
is reached. Therefore if $`w_n`$ denotes that minimum, the pairing
of any of our products equals $`p^{\sum\rho(l_i)-w_n}`$ times the
pairing of its canonical product on the same set of rows. Write
$`V_n`$ for the sum of these canonical pairings over all $`n`$-subsets
of rows. In particular $`V_n`$ is independent of the assignment of
the indices to the rows in each set.

We claim that

```math
n V_n=0\pmod{p^e}\qquad (3\le n\le M),            \tag{2}
```

except that if $`x=py`$ and $`n=p+1`$ we claim only
$`p n V_n=0\pmod{p^e}`$. Proceed by decreasing $`n`$. On each set of
$`n-1`$ rows use the canonical list for $`n`$ with one smallest index
$`\ell`$ omitted, and multiply its product by $`U_\ell=\binom E\ell`$.
After pairing this gives zero, since the scalar has valuation
$`\rho(\ell)-1`$ and one remaining index $`v`$ satisfies
$`v+\ell<M`$, hence $`\rho(v)+\rho(\ell)\ge e+1`$.

Expand $`U_\ell`$ by Vandermonde on the $`Q_i`$. Terms touching an
existing row vanish. On summing over the $`(n-1)`$-sets the terms
with one new row are $`b_\ell n V_n`$. Terms with $`k\ge2`$ new rows,
for a fixed ordered list of their positive indices summing to
$`\ell`$, contribute a unit times

```math
\binom{n'}k p^\eta V_{n'},
        \qquad n'=n+k-1,\qquad
        \eta=\sum\rho(l_i)-w_{n'}\ge0 .                          \tag{3}
```

Here the sum in $`\eta`$ is over the whole new list including
the $`n-1`$ previously retained factors. Order the new rows by
any fixed order before assigning the new indices. Then each
$`n'`$-set occurs $`\binom{n'}k`$ times, proving the coefficient.

By induction it suffices to pay a loss of
$`\min(v_p(n'),v_p(k))`$ powers in (3), since
$`\binom{n'}k=(n'/k)\binom{n'-1}{k-1}`$, with one extra power
if $`n'`$ is exceptional. When the canonical list for $`n`$ contains
$`p\ell`$, one has $`\eta\ge k-1`$. Indeed replace the $`k`$ new
indices by powers of $`p`$ as above, reduce one $`p\ell`$ to $`\ell`$,
and multiply all $`k`$ new indices by $`p`$. This fits the same total
cost and lowers the total $`\rho`$ by $`k-1`$. This pays the loss.
If $`n'`$ is exceptional then $`p\nmid n'`$, and $`k-1\ge1`$ still
suffices.

Suppose instead the old list consists only of $`\ell`$. Then
$`n\not\equiv1\bmod p`$ unless $`n`$ itself is exceptional.
In fact $`\ell\le y`$ for $`n\ge2`$. If $`\ell<y`$, then $`M/\ell`$ is
divisible by $`p`$ and $`0\le M/\ell-n\le p-2`$ by maximality.
For $`\ell=y`$ and $`n\ge3`$, necessarily $`x=py`$ and
$`3\le n\le p+1`$, which also proves the assertion. In the
nonexceptional case $`n'`$ and $`k`$ cannot both be divisible by $`p`$.
If $`n'=p+1`$ is exceptional then $`\ell=y`$ and each of the $`k`$
new indices is below $`y`$, whereas all the canonical indices for
$`n'`$ equal $`y`$. Thus $`\eta\ge k`$, paying the extra power.
Finally for exceptional $`n`$ the identity $`n'=p+k`$ gives
$`\min(v_p(n'),v_p(k))\le1`$. Multiplying the original equation by
$`p`$ takes care of this loss and completes the induction.

Now pair $`U_xU_y`$. The pairing has valuation exactly $`e-1`$.
But $`U_y R_x`$ vanishes, since every factor in $`R_x`$ has index
below $`x`$ and (1) gives at least $`\rho(x)+1`$ powers on its row.
Thus we may replace $`U_x`$ by $`X_x`$. In $`X_xX_y`$ use the $`y`$ row
to extract $`\rho(y)`$ powers with tester $`B_i`$ of cost $`d`$, then
the $`x`$ row to extract another $`\rho(x)`$ powers. This gives zero.

It remains to treat $`X_xR_y`$. This has exactly the form of the
$`k\ge2`$ terms (3) starting with $`n=2`$, since the canonical list
for two is $`(x,y)`$. If $`x=py`$ the preceding argument with a
larger index gives zero directly, using (2). If $`x=y`$ there is
no exception, and $`n'=k+1`$ is coprime to $`k`$, so (2) again gives
zero. This contradiction proves the upper bound.

## Lower bound with one possible active source

Use [the deterministic terminal criterion](pointed-torsion-all.md)
at width $`k=r+t-1`$. We prove the lower bound

```math
t=\min\{\max(J,d+F)-1,\ M-1\}.
```

When $`t=J-1`$ use the deterministic source there. Otherwise take
the graded ordinary source with precision
$`w(s)=a-\lfloor\log_p s\rfloor`$ on $`1\le s<d'=\min(d,P)`$
positions as in the height-one argument there. This only requires
$`r\ge2d'-1`$.

Use a signed law on activation counts given by

```math
\mu(g)=p g(0)+\alpha(g(1)-g(0)),
```

where $`\alpha=-1`$ except for $`p=2`$, $`e=2b+1`$ odd, when
$`\alpha=-1+2^b`$. Under activation of one core take its index
uniformly among a number of cores prime to $`p`$ as usual.
The law has integral coefficients at $`p`$.

For $`s+j\le t`$, $`j\ge1`$, consider an upstream observation on $`s`$
positions and the occupancy of $`j`$ specified outputs at the empty
layer. If $`s\ge d'`$ then $`d'=d`$ and $`j<F`$ since $`M\le P`$.
In this case $`\binom{E+P}j`$ vanishes modulo $`p^e`$.
For $`0<s<d'`$ the difference between active and inactive
projections supplies $`w(s)`$ powers. This suffices since

```math
\lfloor\log_p s\rfloor+\lfloor\log_p j\rfloor\le 2a-e-1,
```

and $`v_p\binom{E+P}j\ge a-1-\lfloor\log_p j\rfloor`$.
Indeed $`M`$ is the smallest possible sum of two powers of $`p`$
whose exponent sum is $`2a-e`$, by balancing the exponents.

It remains to verify cancellation for the common upstream weight.
Put $`D(Z)=(1+Z)^E-1`$. The required positive-degree coefficients
through degree $`t`$ are those of

```math
(1+D)\big(p+\alpha((1+D)^p-1)\big)-p
       =(1+\alpha)pD+\alpha\sum_{m=2}^{p+1}\binom{p+1}m D^m .
```

For any two positive degrees of sum below $`M`$, the corresponding
coefficients of $`D`$ have combined valuation at least $`e-1`$ by the
same bound on exponents. Since $`M\le2E`$ at most one factor can
be a unit, occurring in degree $`E`$. Thus every term with $`m\ge3`$
vanishes modulo $`p^e`$. For odd $`p`$ the quadratic term also
vanishes by its multiplier. For $`p=2`$ the mixed terms of $`D^2`$
have an extra factor of two. A diagonal term has even valuation,
so only $`e=2b+1`$ odd needs checking. A diagonal term of valuation
$`2b`$ then has both degrees $`y=2^{a-b-1}`$ since $`M=3y`$.
It cancels modulo $`2^e`$ with the term of the same degree $`2y`$
in $`(1+\alpha)2D=2^{b+1}D`$, also of valuation $`2b`$.
All other positive degrees below $`M`$ in this linear term vanish.
This proves the criterion.

## Lower bound with several active sources

For $`e=2,3`$ we prove the additional lower bound
$`t=\min(d,H+J-1)`$. It is needed only when $`d\ge M`$ and $`p\ge3`$.
Take again $`k=r+t-1`$, using the same graded source and the
permutation system. Use the rational law on counts $`T=0,\ldots,p-1`$
defined by

```math
\mu(g)=p\sum_{l=0}^{p-1}
                         \binom{-1/p}l\Delta^l g(0)
```

with $`\Delta`$ the forward difference. Thus
$`\mu(\binom Tn)=p\binom{-1/p}n`$ for $`0\le n<p`$ and zero for
$`n\ge p`$. The nonzero values have valuation $`1-n`$.
Choose uniformly the indicated number of active cores.

On the restricted contexts, the pin and their subsets, these
tables are $`p`$-integral. Indeed the usual discount, using $`d'`$
in place of $`d`$, charges at most $`d'+t-1\le2d'-1`$ positions.
Thus among $`n`$ ordinary active differences at most one can have
at least $`d'`$ reads, and all others supply at least one power.
The pin is deterministic. We may therefore use the same reduction
and subsequent completion on unrestricted contexts as in the
[interaction construction](pointed-torsion-all.md).

To check the terminal criterion take $`s+j\le t,\ j\ge1`$. An
upstream term on $`n`$ active differences and $`j`$ occupied outputs
involves

```math
\mu\left(\binom Tn\binom{E+PT}j\right)
```

up to a scalar denominator prime to $`p`$ and the projections of
the differences. For $`n\ge p`$ this vanishes. For $`n<p`$, compare
with the full Newton expansion evaluated at $`T=-1/p`$ with
multiplier $`p`$, where the displayed expression is zero. Thus
we need only check omitted terms with $`n+b\ge p`$. Up to sign
they are

```math
p\binom{-1/p}n\binom{-1/p-n}b
       [Z^j](1+Z)^{E+Pn}\big((1+Z)^P-1\big)^b .
```

Indeed this follows from the forward difference formula on
$`\binom Tn g(T)`$ used in the interaction construction.

There are $`m=n+b`$ positive slot sizes, comprising the $`n`$ read
counts and the $`b`$ positive degrees selected in the last power.
Their sum is at most $`t\le H+J-1\le P-1`$. The read counts are
below $`d'`$ since $`s<t\le d'`$. A slot of size $`x`$ thus supplies
valuation at least $`w(x)=a-\lfloor\log_p x\rfloor`$.
After including the displayed binomials the valuation is at least

```math
1+\sum_x(w(x)-1)-v_p(b!).
```

There are at most $`p-1`$ slots of size at least $`E`$. If there are
$`p-1`$ such slots all others have size below $`J`$, so each other
slot contributes at least $`e-1`$ to the sum. If there are at most
$`p-2`$ such slots, the sum is at least $`m-p+2`$. In either case
it is at least $`m-p+e-1`$.

Now $`v_p(b!)\le m-p`$ except possibly when $`m=b=p`$. This is
immediate for $`b\le p`$ and for $`b>p`$ follows from
$`v_p(b!)\le(b-1)/(p-1)`$ and integrality, using $`p\ge3`$.
When $`m=b=p`$, any unequal selection of degrees in the $`p`$th
power has multinomial coefficient divisible by $`p`$. If all
degrees are equal they are below $`E`$, and the sum of excesses
is at least $`p\ge e`$. Thus every contribution vanishes modulo
$`p^e`$ as required.

## Combining the bounds

For $`e=2,3`$ the two lower bounds together give the stated minimum,
since $`M=E+J\le H+J`$. At $`p=2`$ where $`M=H+J`$ the first alone
suffices. For $`e\ge4`$ one has $`M\le H`$. In addition to the
one-source law we use the integer lower bound at
$`t=\min(d,H)`$ from the construction of
[the upper range of arities](pointed-ramified.md). We verify its
application beyond the arity range there.

Take $`d'=\min(d,P)`$ in the source measure, which is permissible
as $`r\ge2d'-1`$. For $`m\ge1`$ full slots and $`b_i`$ smaller slots
at prices $`p^i`$, the integer construction at height one requires
cost at least $`d'+t`$ before a denominator can occur after
scaling by $`p`$. This is immediate for $`m\ge2`$. For $`m=1`$ the
denominator condition would require

```math
v_p\left((1+\sum b_i)!\right)
       -\sum_i(a-1-i)b_i\ge1 .
```

Then $`\sum_i p^i b_i\ge H`$ by the factorial bound as in that proof.
The formal full slot argument handles $`m=0`$. The integer witnesses
reduce modulo $`p^e`$. Taking the larger of the two lower bounds
proves the formula for $`e\ge4`$.

## Coefficient precision above $`a`$

For every $`e\ge a+1`$ at prescribed mass $`p`$ in
$`\mathbb Z/p^e\mathbb Z`$, the exact extra width is $`\min(d,H)`$.
This also holds at height one in every coefficient group without
$`p`$-torsion. The lower bound by the integer construction was proved
above and applies to every mass in $`pM`$.

For the upper bound with cyclic coefficients reduce to precision
$`e=a+1`$. The ordinary contraction $`L(f)=pL(Bf)\bmod p^2`$
from the lifted contradiction with $`C=E`$ holds whenever the
tester fits beside one row. Iterating it twice gives the bound $`d`$.
For the bound $`H`$ use the product $`U_E^{p-1}U_1`$ in the argument
at budget $`H+J-1`$, now with $`J=1`$. Indeed $`v_p(U_1)=a-1=e-2`$,
$`R_1=0`$, and the row substitution

```math
Q_i\equiv\frac{P}{\binom P E}\binom{Q_i}E
                                               \pmod{p^{a+1}}
```

holds since the ratio has valuation $`a-1`$ and the terms with
multiple positive parts at degree $`E`$ have valuation at least
four. Thus the same contradiction applies.

Finally any single witness over a group without $`p`$-torsion lies
in a finitely generated subgroup containing the mass and one of
its $`p`$th roots. At least one free coordinate has mass of valuation
one. Project there, reduce modulo $`p^{a+1}`$ and rescale the unit
to recover the cyclic upper bound.

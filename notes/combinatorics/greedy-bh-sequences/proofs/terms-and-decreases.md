# Exact terms and decreases

Let $`g=(1,\gamma_1(h),\ldots,\gamma_{k-1}(h))`$ denote the preceding place values, with $`\gamma_1(h)=1`$. A trial for the next term has a unique Euclidean digit vector against these increasing places. The signed collision criterion and the fixed-index theorem are stated and proved in the [companion paper](../paper/paper.tex). The [fifth-term note](../../greedy-bh-fifth-term/README.md) supplies the exact fifth-term formula used below.

## The sixth term

Write $`h=30t+r`$, where $`0\le r<30`$, and put $`H=h+1`$, $`B=h^2+h+1`$, and

```math
C=h^2\left\lfloor\frac{h+3}{2}\right\rfloor+\left\lfloor\frac{3h+2}{2}\right\rfloor.
```

The place $`C`$ is the fourth positive term. The fifth term $`D=\gamma_5(h)`$ is given by the preceding note. The following table gives canonical digits $`(a_1,a_2,a_3,a_4,a_5)`$ such that, for all sufficiently large $`t`$,

```math
\gamma_6(h)=a_1+a_2H+a_3B+a_4C+a_5D.
```

| $`r`$ | $`a_1`$ | $`a_2`$ | $`a_3`$ | $`a_4`$ | $`a_5`$ |
|---:|---:|---:|---:|---:|---:|
| 0 | $`t+2`$ | $`23t+1`$ | $`7t`$ | $`6t-1`$ | $`16t`$ |
| 1 | $`24t+2`$ | $`18t+1`$ | $`6t+1`$ | $`8t`$ | $`16t`$ |
| 2 | $`23t+3`$ | $`7t`$ | $`t+1`$ | $`6t`$ | $`16t+1`$ |
| 3 | $`7t+1`$ | $`23t+3`$ | $`7t`$ | $`6t`$ | $`16t+1`$ |
| 4 | $`t+3`$ | $`23t+4`$ | $`7t`$ | $`6t`$ | $`16t+2`$ |
| 5 | $`24t+5`$ | $`18t+3`$ | $`6t+2`$ | $`8t+1`$ | $`16t+2`$ |
| 6 | $`23t+6`$ | $`7t+1`$ | $`t+1`$ | $`6t+1`$ | $`16t+3`$ |
| 7 | $`7t+2`$ | $`23t+6`$ | $`7t+2`$ | $`6t`$ | $`16t+4`$ |
| 8 | $`23t+7`$ | $`7t+1`$ | $`t+1`$ | $`6t+2`$ | $`16t+4`$ |
| 9 | $`7t+2`$ | $`23t+8`$ | $`7t+2`$ | $`6t+1`$ | $`16t+4`$ |
| 10 | $`t+3`$ | $`23t+9`$ | $`7t+2`$ | $`6t+1`$ | $`16t+5`$ |
| 11 | $`24t+10`$ | $`18t+7`$ | $`6t+3`$ | $`8t+3`$ | $`16t+5`$ |
| 12 | $`t+2`$ | $`23t+10`$ | $`7t+3`$ | $`6t+2`$ | $`16t+6`$ |
| 13 | $`7t+4`$ | $`23t+10`$ | $`t+1`$ | $`6t+2`$ | $`16t+7`$ |
| 14 | $`23t+12`$ | $`7t+3`$ | $`t+1`$ | $`6t+3`$ | $`16t+7`$ |
| 15 | $`24t+13`$ | $`18t+9`$ | $`6t+4`$ | $`8t+4`$ | $`16t+7`$ |
| 16 | $`t+3`$ | $`23t+13`$ | $`7t+3`$ | $`6t+3`$ | $`16t+8`$ |
| 17 | $`7t+4`$ | $`23t+14`$ | $`7t+4`$ | $`6t+2`$ | $`16t+9`$ |
| 18 | $`23t+15`$ | $`7t+4`$ | $`t+1`$ | $`6t+4`$ | $`16t+9`$ |
| 19 | $`7t+5`$ | $`23t+15`$ | $`7t+5`$ | $`6t+3`$ | $`16t+10`$ |
| 20 | $`23t+17`$ | $`7t+4`$ | $`t+2`$ | $`6t+3`$ | $`16t+11`$ |
| 21 | $`24t+18`$ | $`18t+13`$ | $`6t+5`$ | $`8t+6`$ | $`16t+10`$ |
| 22 | $`t+3`$ | $`23t+18`$ | $`7t+5`$ | $`6t+4`$ | $`16t+11`$ |
| 23 | $`7t+6`$ | $`23t+18`$ | $`7t+5`$ | $`6t+4`$ | $`16t+12`$ |
| 24 | $`23t+20`$ | $`7t+5`$ | $`t+2`$ | $`6t+4`$ | $`16t+13`$ |
| 25 | $`7t+7`$ | $`23t+19`$ | $`t+1`$ | $`6t+5`$ | $`16t+13`$ |
| 26 | $`23t+21`$ | $`7t+6`$ | $`t+1`$ | $`6t+5`$ | $`16t+14`$ |
| 27 | $`7t+6`$ | $`23t+22`$ | $`7t+6`$ | $`6t+4`$ | $`16t+14`$ |
| 28 | $`t+4`$ | $`23t+23`$ | $`7t+6`$ | $`6t+4`$ | $`16t+15`$ |
| 29 | $`7t+7`$ | $`23t+23`$ | $`7t+7`$ | $`6t+5`$ | $`16t+15`$ |

It follows that $`\gamma_6(h)=\frac8{45}h^5+O(h^4)`$. The least eventual period is $`30`$. Some lower-degree coefficients are negative. In fact the table gives the formula for every $`h\ge11`$. At smaller orders,

| $`h`$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $`\gamma_6(h)`$ | 30 | 124 | 368 | 926 | 2214 | 4181 | 8043 | 13818 | 23614 |

The table's formal constituent values fail exactly at $`h=3,4,5,7,9,10`$ in the range $`h\ge2`$. At $`h=10`$ the formal value is $`23180`$, whereas the true value is $`23614`$. Thus no quasipolynomial of any period agrees with $`\gamma_6`$ at every order $`h\ge5`$. Nevertheless $`\gamma_6(h+1)>\gamma_6(h)`$ for every $`h\ge2`$.

The formula proof starts from the signed collision test. Any collision of multiplier at least two is ruled out once the top digit is large enough. For multiplier one, the integer kernel of the preceding place vector has a triangular basis. Dividing by $`t`$ gives a fixed invertible limit matrix, so every relevant carry lies in a bounded set. The limiting digit slopes lie in a compact polytope cut out by signed positive and negative budget inequalities. Its vertices lie on a denominator-six grid. An exact subdivision isolates twelve feasible centers in each parity configuration. At each center there are five tight carries. Their signed rows give an integer system of inequalities for the bounded digit offsets. A residue calculation modulo five finds the least feasible top offset, and comparison in positional order selects the greedy candidate. The formulas are then checked at all remaining orders by finite exact arithmetic. The programs [sixth.py](../replay/sixth.py), [all_orders.py](../replay/all_orders.py), and [small.py](../replay/small.py) implement these finite steps.

## Leading-coefficient rule

The leading coefficients at the next index are determined by a finite optimization on the preceding digit lattice. Fix $`k\ge3`$, let $`d=k-2`$, and suppose the preceding terms are polynomial on a progression, with leading coefficients $`c_i`$. Put $`a_i=c_{i+1}/c_i`$ for $`1\le i\le d`$ and $`Q=\prod_{i=1}^d[0,a_i]`$. The preceding Euclidean digits produce an integer kernel basis $`K`$ whose first $`d`$ rows are $`hL+O(1)`$, with $`L`$ upper triangular and diagonal $`(-a_1,\ldots,-a_d)`$. Its determinant has absolute value $`c_{k-1}`$.

Let $`\tau`$ be the least $`u\in[1/k!,1]`$ for which some $`y\in Q`$ satisfies, for every integer $`m`$ with $`1\le m\le k!`$ and every $`n\in\mathbb Z^d`$,

```math
P(my+Ln)+mu\ge1\quad\text{or}\quad N(my+Ln)\ge1.
```

This is a finite rational optimization. If either inequality fails strictly, then $`my+Ln\in[-1,1]^d`$. Since $`L`$ is invertible, only finitely many $`n`$ can be relevant. Each positive or negative cost is a maximum of signed subset sums, so the feasible set is a finite union of rational polytopes. The top coordinate $`u=1`$ is feasible, and a vertex attains the minimum. The next leading coefficient is exactly

```math
c_k=c_{k-1}\tau.
```

For the lower bound, take any convergent subsequence of the true lower digits divided by $`h`$. The top digit ratio tends to $`c_k/c_{k-1}`$. If both limiting collision costs were below one, the signed collision criterion would give a collision for all large orders. Thus every limit is feasible and $`c_k/c_{k-1}\ge\tau`$. For the upper bound, start at a minimizing pair $`(y,\tau)`$ and use digits $`\lfloor hy_i\rfloor-A`$ below the top and $`\lceil h\tau\rceil+B`$ at the top. Only finitely many carries can remain close to a collision because the upper block of $`K/h`$ has a bounded inverse. Choose $`A`$ and then $`B`$ large enough to break all equalities in the negative and positive budgets. The resulting trial is admissible and has leading coefficient $`c_{k-1}\tau`$. This proves the rule. Exact rational searches apply it successively to obtain the displayed coefficients.

## Leading coefficients at indices seven through ten

Set $`R=\{1,5,11,15,21\}\pmod {30}`$. The following leading coefficients and eventual periods are exact.

| Term | Leading coefficient on $`R`$ | Leading coefficient off $`R`$ | Least eventual period |
|---:|---:|---:|---:|
| $`\gamma_7`$ | $`230/3375`$ | $`224/3375`$ | 300 |
| $`\gamma_8`$ | $`1219/50625`$ | $`728/28125`$ | 600 |
| $`\gamma_9`$ | $`5025937/546750000`$ | $`84539/10546875`$ | 54000 |
| $`\gamma_{10}`$ | $`239289886507/88573500000000`$ | $`1075251541/379687500000`$ | 324000 |

These two-class tables are asymptotic summaries. Each term has an exact eventual digit formula over its full least period. In a typical row the formula has the form

```math
\gamma_k(h)=(sV+A_{p,r})\cdot(\gamma_1(h),\ldots,\gamma_{k-1}(h)),
\qquad h=ps+r.
```

Here $`V`$ is the digit-slope vector and $`A_{p,r}`$ is an integer intercept. The complete output is generated by [exact_seventh.py](../replay/exact_seventh.py), [exact_eighth.py](../replay/exact_eighth.py), [exact_ninth.py](../replay/exact_ninth.py), and [tenth.py](../replay/tenth.py). The outputs contain respectively 135, 350, 4300, and 57000 affine rows. The tenth-term formula has no explicit onset in the proof. The ninth-term sign proof also gives no explicit starting order. The seventh-term formula is valid from $`h=92`$ and fails at 91. No cutoff is claimed for the eighth-term formula.

The five slope configurations used in those tables are shown below. Rows 1–4 have the first listed period and subdivide the complement of $`R`$. Row 5 has the second listed period and corresponds to $`R`$. The coordinates of each vector are the digits at places $`1,\gamma_2,\ldots,\gamma_{k-1}`$, followed by the top digit slope.

```text
gamma_7: periods 150, 60
  (53,58,11,76,33,56)   (58,11,53,76,33,56)
  (13,58,53,76,33,56)   (13,58,11,76,33,56)
  (0,1,21,35,16,23)

gamma_8: periods 300, 600
  (139,251,61,100,40,43,117)   (251,61,139,100,40,43,117)
  (149,251,139,100,40,43,117)  (149,251,61,100,40,43,117)
  (211,221,282,244,265,142,212)

gamma_9: periods 3000, 10800
  (1322,2798,1357,35,1133,733,472,929)
  (2798,1357,1322,35,1133,733,472,929)
  (221,2798,1322,35,1133,733,472,929)
  (221,2798,1357,35,1133,733,472,929)
  (4696,9818,1930,3486,2193,1576,1981,4123)

gamma_10: periods 36000, 162000
  (75,23805,9607,2420,8462,10975,10540,4959,12719)
  (23805,9607,75,2420,8462,10975,10540,4959,12719)
  (24438,23805,75,2420,8462,10975,10540,4959,12719)
  (24438,23805,9607,2420,8462,10975,10540,4959,12719)
  (140577,73871,43134,8059,15893,39659,21260,31759,47611)
```

For example, the seventh-term intercepts begin with $`A_{150,0}=(4,-1,1,-3,-2,0)`$ and $`A_{60,1}=(1,1,1,0,0,0)`$. The eighth-term table has $`A_{300,0}=(1,-8,0,0,2,-5,3)`$ and $`A_{600,1}=(1,0,2,-1,0,1,0)`$. The scripts generate every remaining intercept exactly.

The leading calculation iterates the same collision geometry. Given the previous place values, their integer relations form a triangular kernel matrix $`K`$. After scaling digits by the order, its first rows converge to an invertible matrix $`L`$. A limiting digit vector $`y`$ and top slope $`u`$ must satisfy, for each relevant multiplier $`m`$ and translate $`n`$,

```math
P(my+Ln)+mu\ge 1\quad\text{or}\quad N(my+Ln)\ge1,
```

where $`P(z)=\sum_i\max(z_i,0)`$ and $`N(z)=P(-z)`$. Only bounded multipliers and carries can be active. Minimizing $`u`$ gives the next leading coefficient as a multiple of the previous one. Exact rational branch-and-bound certifies the candidate and excludes every smaller value. At the next stage, the active signed rows constrain integer offsets. Solving those residue-constrained systems yields the complete affine tables. The leading and offset searches use exact integer or rational arithmetic. The tables are not polynomial fits to computed greedy terms.

The fifth through tenth leading coefficients also satisfy a finite alternating pattern on $`R`$: the coefficient is larger there at indices seven and nine, and smaller there at eight and ten. This observation does not assert a pattern for any later index.

## Decrease classifications

For sufficiently large $`h`$, the exact descent sets are as follows.

| Term | Condition for $`\gamma_k(h+1)<\gamma_k(h)`$ | Density |
|---:|---|---:|
| $`\gamma_7`$ | $`h\bmod30\in R`$ | $`1/6`$ |
| $`\gamma_8`$ | $`(h+1)\bmod30\in R`$ or $`h\bmod300\in S_8`$ | $`61/300`$ |
| $`\gamma_9`$ | $`h\bmod30\in R`$ | $`1/6`$ |
| $`\gamma_{10}`$ | $`(h+1)\bmod30\in R`$ or $`h\bmod36000\in S_{10}`$ | $`188/1125`$ |

Here

```math
S_8=\{23,58,73,88,103,109,173,208,223,238,253\}\pmod {300}
```

and

```math
\begin{aligned}
S_{10}=\{&2394,2694,2844,5394,5694,8394,11394,24144,\\
&27144,29844,30144,32694,32844,33144,35694,35844\}\pmod {36000}.
\end{aligned}
```

The $`S_8`$ classes have equal leading coefficients on the two adjacent orders, so their decreases appear only in lower-order terms. For $`h\equiv23\pmod{300}`$, for example, the successive ratio tends to one from below. The descent classes for terms seven and eight are disjoint and account for exactly $`37/100`$ of all sufficiently large orders. Through term ten the union has density $`1667/4500`$.

The seventh term is classified at every order, not only eventually. For all integers $`h\ge1`$,

```math
\gamma_7(h+1)<\gamma_7(h)
\quad\Longleftrightarrow\quad
h\ge245,\quad h\bmod30\in R,\quad h\notin\{255,275\}.
```

Every other step is strictly increasing. The first drop is

```math
\gamma_7(245)=14981306408989>14962890868513=\gamma_7(246).
```

The exact formula's validity from $`h=92`$ follows by finite collision checks on affine progressions. The direct prefix computation proves there is no earlier drop. This classification resolves the universal strict-increase question negatively. The eighth through tenth descent classifications are eventual, with no explicit thresholds in the ninth- and tenth-term proofs. The scripts in [replay](../replay/README.md) generate and check the tables and signs.

## What is not established

The source proves no explicit starting cutoff for the eighth-, ninth-, or tenth-term eventual formulas. It does not show that the tenth-term formula holds from a particular first order. It also does not determine whether infinitely many indices each have infinitely many decreases. The alternating leading pattern through index ten is finite evidence backed by exact proofs only for those terms. No general continuation is asserted.

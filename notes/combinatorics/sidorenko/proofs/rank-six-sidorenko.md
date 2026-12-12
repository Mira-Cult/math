# A rank-six case of the five-rung Möbius inequality

Write $`H=H_0`$ for the bipartite graph with vertices $`a_i,b_i`$ and
edges $`a_i b_{i+j}`$ for $`i\in\mathbb Z/5\mathbb Z`$ and
$`j\in\{-1,0,1\}`$. Shifting the $`b`$-indices identifies it with
$`K_{5,5}\setminus C_{10}`$. The two vertex classes use independent
probability laws, one common law on $`X`$ for the $`a`$-vertices and
one on $`Y`$ for the $`b`$-vertices.

**Proposition.** Every nonnegative
finite rectangular matrix $`W`$ of real rank at most six, with arbitrary
probability laws on its rows and columns, satisfies
$`t(H,W)\ge (\mathbb E W)^{15}`$.
The conclusion also holds for [0,1]-valued measurable kernels of integral
operator rank at most six, in particular symmetric graphons of that rank.
No definiteness or lower density assumption is needed.

Peng and Wu, [10.5281/zenodo.25032663](https://doi.org/10.5281/zenodo.25032663),
10 December 2026, §6.3 identify unrestricted rank three as a remaining
case. We use their rung transfer (§1), normalization (Theorem 2.1), and
symmetric and exterior splitting (§4, equations (3)–(4)). We include the
finite arguments. The main estimate below comes from expanding the
fourth trace around the constant triple kernel.

## Reduction and notation

For a finite matrix of positive mean p, choose nonnegative functions h,l
of unit $`L^{3/2}`$ norm on the respective sides maximizing
$`M=\mathbb E W(X,Y)h(X)l(Y)`$. They exist by compactness after removing
null atoms, and $`M\ge p`$. Equality in each one-sided Hölder optimization
gives $`Wl=M\sqrt h,\ W^*h=M\sqrt l`$, writing matrices as integral
operators with their probability laws. On their positive supports replace
the laws by $`h^{3/2}\mu,l^{3/2}\nu`$ and use the new kernel
$`W/(M\sqrt{hl})`$. The two degree functions become one, and rank cannot
increase. The original density is at least $`M^{15}`$ times the new one,
by restricting to those supports and cancelling three half-powers at each
vertex. The zero-mean case is immediate. Thus use a finite mean-one
biregular W throughout the proof.

Write $`U=W-1`$, $`P_X=WW^*`$, $`L_X=P_X-1=UU^*`$, and similarly on Y
using the adjoints. Define

```math
D_X(a,b,c)=\mathbb E_y W(a,y)W(b,y)W(c,y),\qquad S_X=D_X-1,
```

and likewise $`D_Y,S_Y`$. Subscripts always denote the space of the
arguments. Put

```math
x=\mathbb E L_X^2=\mathbb E L_Y^2=t(C_4,W)-1,\qquad
 m=1+w=\mathbb E D_X^3=\mathbb E D_Y^3=t(K_{3,3},W).
```

Powers in expectations are pointwise. The transfer T on the rung law
$`d\pi=W\,d\mu\,d\nu`$ has symmetric kernel
$`C((a,b),(c,d))=W(a,d)W(c,b)`$.
Multiplying the terms around a cycle gives

```math
\mathrm{tr}T^5=t(H,W),\quad
 \mathrm{tr}T^3=m,\quad
 \mathrm{tr}T^4=\mathbb E\prod_{I\in\binom{[4]}3}D_Y(Y_I)
 \le \rho m,
\qquad\text{(1)}
```

where $`\rho`$ is the largest eigenvalue of T. Indeed, the four cyclic
consecutive triples are precisely the four three-element subsets.

To prove the last inequality in (1), first take W strictly positive.
The argument applies in every rank, even without a degree condition.
Choose a positive eigenfunction f of T for $`\rho`$. It exists by the
Rayleigh principle, since taking absolute values does not lower a
maximal quotient and T maps nonzero nonnegative functions to strictly
positive ones. Put

```math
F(a,b)=\mathbb E_X W(X,a)W(X,b)f(X,b).
```

Expanding the definitions gives

```math
\mathbb E_c D_Y(a,b,c)F(b,c)
 =\mathbb E_X W(X,a)W(X,b)(Tf)(X,b)=\rho F(a,b).
```

For fixed $`Y_1,\ldots,Y_4`$, abbreviate
$`D_{ijk}=D_Y(Y_i,Y_j,Y_k)`$, $`F_{ij}=F(Y_i,Y_j)`$.
The geometric mean over all 24 permutations of the indices of

```math
D_{123}^3 D_{124}\,F_{24}/F_{12}
```

is the tetrahedral product in (1). Indeed the F factors cancel because
each ordered pair occurs equally often above and below, and each
unordered triple has total exponent 24 across the permutations.
The arithmetic mean bounds the geometric mean. Integrating the
unpermuted expression over $`Y_4`$ first gives $`\rho D_{123}^3`$,
so the full integral is $`\rho m`$. All permutations have the same
integral, proving (1). For nonnegative W take the limit from
$`W+\epsilon`$, using continuity of the eigenvalues of the symmetric
matrix with entries $`\sqrt{\pi_i\pi_j}C(i,j)`$, with zero-mass states
included as zeros.

Returning to the mean-one biregular setting, the constant-vector
Rayleigh quotient is $`1+x`$, so $`m\ge\rho^3\ge(1+x)^3`$ by (1).
We will also use the bound
$`\mathbb E\prod_{I\in\binom{[4]}3}|S_Y(Y_I)|\le\|S_Y\|_3^4`$,
by integrating one variable at a time with three-factor Hölder on
the factors containing it.

## Deficit bound for triples

For any finite mean-one biregular kernel $`W=1+U`$,

```math
\mathbb E(S_Y)_-^3 \le 3x+\tfrac7{27}(\mathbb E U^2)^2.
\qquad\text{(D)}
```

Set $`Q=\mathbb E_X U_+(X,\cdot)^{\otimes3}\ge0`$. Since $`S_Y\ge-1`$,
the left side is at most $`\mathbb E (S_Y-Q)^2`$.
Write $`u,v`$ for two independent row sections of U and abbreviate

```math
a=\langle u_+,v_+\rangle,\quad b=\langle u_-,v_-\rangle,\quad
 c=\langle u_+,v_-\rangle,\quad d=\langle u_-,v_+\rangle,\quad
 m_u=\mathbb E u_-=\mathbb E u_+,\quad m_v=\mathbb E v_-=\mathbb E v_+.
```

Then $`m_u\ge\max(b,c),\ m_v\ge\max(b,d)`$, as $`u_-,v_-\le1`$.
Expanding the three terms of the square gives

```math
\mathbb E (S_Y-Q)^2 =3x+\mathbb E_{u,v} E,\quad
 E=(a+b-c-d)^3+a^3
 -(a-c)^2(a-c+3m_u)-(a-d)^2(a-d+3m_v).
```

Indeed $`\mathbb E S_Y^2=3x+\mathbb E\langle u,v\rangle^3`$,
$`\mathbb E Q^2=\mathbb E a^3`$, and the mixed term follows by expanding
$`\langle u_+,1+v\rangle^3-m_u^3`$, using
$`\mathbb E_v(a-c)=0`$, then symmetrizing in $`u,v`$.

It suffices to prove $`E\le(7/27)\|u\|_2^2\|v\|_2^2`$.
Note that $`H_*=\|u\|_2\|v\|_2`$ is at least $`a+b+c+d`$ by
Cauchy–Schwarz and at least $`b/(1-b)`$. For the latter, use

```math
H_*\ge\|u_-\|_2\|v_-\|_2+\|u_+\|_2\|v_+\|_2
 \ge b+\frac{m_um_v}{\sqrt{(1-m_u)(1-m_v)}}\ge b+\frac{b^2}{1-b}.
```

Here $`u_+`$ is supported on mass at most $`1-m_u`$, and similarly for v.
The masses $`m_u,m_v`$ are strictly below one since $`u,v`$ are centered and
at least −1.

If $`cd\le b^2`$ and $`b>0`$, put $`r=a/b,\ s=c/b,\ t=d/b`$.
Replacing $`m_u,m_v`$ by b, then maximizing the resulting quadratic over r, yields

```math
E/b^3\le
 -3r^2+3(1+2st)r+1-3(s+t)+6st-3st(s+t)
 \le\tfrac74-3[(s+t)(1+st)-3st-s^2t^2]\le\tfrac74 .
```

The bracket is at least $`z(1-z)(z^2-z+2)`$ for $`z=\sqrt{st}\le1`$.
Therefore $`E\le\tfrac74 b(1-b)^2 H_*^2\le\tfrac7{27}H_*^2`$.
If $`b=cd=0`$, use the replacement $`m_u=m_v=b`$ as an upper bound
and take $`b\downarrow0`$ in the polynomial bound before division.

If $`cd>b^2`$, write $`z=c+d\ge2b,\ t=z-a`$. Replacing $`m_u,m_v`$ by c,d
respectively gives

```math
E\le b^3-3b^2t-3(z-b)t^2+6cdt.
```

When $`t\le0`$, discard $`6cdt`$ and maximize over t to get
$`E\le b^3+3b^4/(4(z-b))\le7b^3/4`$, as above.
When $`t>0`$, use $`cd\le z^2/4`$ and

```math
8(b^3-3b^2t-3(z-b)t^2+3z^2t/2)\le z(b+2z-t)^2 .
```

Indeed the difference is a quadratic in t with leading coefficient
$`25z-24b>0`$. Its discriminant divided by $`z^4`$ is
$`-144+48q-480q^2+800q^3-192q^4\le -144+24+100<0`$,
where $`q=b/z\le1/2`$. Thus $`E\le z(a+b+c+d)^2/8\le H_*^2/4`$,
as $`c,d\le1`$. This proves (D).

## A centered fourth-trace bound

We establish

```math
\mathrm{tr}T^4\le
 1+6x+4x^{3/2}+12c_0+w^{4/3}+\tfrac{604}{81}xw^{1/3},
 \quad c_0=\|T1-1\|_{L^2(\pi)}^2.
\qquad\text{(2)}
```

For this part write $`a_X=\mathbb E L_X^3\ge0`$, since this is the
squared norm of $`\mathbb E_X U(X,\cdot)^{\otimes3}`$. We have

```math
\mathbb E S_Y^2=\mathbb E P_X^3-1=3x+a_X,\qquad
 w=3\mathbb E S_Y^2+\mathbb E S_Y^3\ge 2\mathbb E S_Y^2\ge6x .
```

As $`S_Y\ge-1`$, this also gives $`\ell_Y^3:=\mathbb E |S_Y|^3\le w`$,
and similarly $`\ell_X^3\le w`$. By interchanging the two sides if
necessary, suppose $`\ell_Y\ge\ell_X`$; transposing W preserves T up to
the coordinate swap.

The centered kernel U has at most five nonzero singular values.
Their fourth power sum is x, so $`(\mathbb E U^2)^2\le5x`$.
By (D),

```math
\ell_Y^3=w-3(3x+a_X)+2\mathbb E(S_Y)_-^3
 \le w-\tfrac{11}{27}x-3a_X .
\qquad\text{(3)}
```

For fixed $`d\in Y`$ consider the operator with kernel $`S_Y(d,b,c)`$
on Y. Relative to constant and centered functions its blocks are

```math
\begin{pmatrix}0&v_d^*\\v_d&F_d\end{pmatrix},\qquad
 v_d(b)=L_Y(d,b),\quad F_d(b,c)=\mathbb E_X W(X,d)U(X,b)U(X,c).
```

The integral of three distinct centered factors in (1) is therefore

```math
b_3=3c_0+\mathbb E_d\mathrm{tr} F_d^3,\qquad
 c_0=\mathbb E_d\langle v_d,F_dv_d\rangle
     =\|(WW^*W)-1\|_{L^2(\pi)}^2 .
\qquad\text{(4)}
```

The last equality follows by integrating $`U(X,b)L_Y(d,b)`$ in b.
Multiplying the three F kernels gives

```math
\mathbb E_d\mathrm{tr} F_d^3
 =\mathbb E D_X(X_1,X_2,X_3)L_{12}L_{23}L_{31}
 \le x^{3/2}+\ell_X(a_X+2x),
\qquad\text{(5)}
```

where $`L_{ij}=L_X(X_i,X_j)`$. The constant term is
$`\mathrm{tr}L_X^3\le x^{3/2}`$. For $`S_X`$, Hölder gives the
factor $`\ell_X`$, and the triangle integral of three $`|L|^{3/2}`$'s
is at most $`(\mathbb E |L|^3)^{3/2}`$ by two-factor Hölder in each
variable. Use $`\mathbb E |L|^3\le a_X+2x`$ since $`L\ge-1`$.

Expanding (1), the single terms vanish and each pair gives x by
integrating the nonshared variables. Thus
$`\mathrm{tr}T^4\le1+6x+4b_3+\ell_Y^4`$.
By $`\ell_X\le\ell_Y`$ and (3), writing $`z=\ell_Y^3\le w`$,

```math
\ell_Y^4+4\ell_X(a_X+2x)
 \le z^{1/3}\left(\tfrac{4w-z}3+\tfrac{604}{81}x\right)
 \le w^{4/3}+\tfrac{604}{81}xw^{1/3}.
```

The last inequality uses $`z^{1/3}(4w-z)\le3w^{4/3}`$, by maximizing
on $`[0,w]`$. Combining this with (4)–(5) proves (2).

## Spectral constraints

The transfer has at most 21 positive eigenvalues. Write
$`W=\sum_{i=0}^r s_i f_i\otimes g_i`$ using the two orthonormal singular
families, $`s_0=f_0=g_0=1,\ r\le5`$, with the nonconstant functions
centered and the singular values in decreasing order. The bound
$`s_i\le1`$ follows from Jensen and biregularity. With
$`e_{ij}(a,b)=f_i(a)g_j(b)`$ the transfer is
$`\sum_{i,j}s_i s_j e_{ij}\otimes e_{ji}`$ on the rung law. For $`i<j`$
the two terms give a positive rank-one form from the sum and a negative
one from the difference, each with coefficient $`s_i s_j/2`$. There
are at most six diagonal and fifteen further positive rank-one forms.

Write $`p_1=\rho,p_2,\ldots,p_{21}`$ for the decreasing positive
eigenvalues padded with zeros, and pad $`s_j`$ with zeros to $`j=5`$.
We have

```math
p_{16+j}\le s_j(1+s_j)\qquad(1\le j\le5).
\qquad\text{(6)}
```

Indeed, after discarding the negative forms, group the constant and
all positive forms with both indices positive into a block of rank at
most $`1+5\cdot6/2=16`$. The other positive forms have mutually
orthogonal vectors $`\sqrt{s_j/2}(e_{0j}+e_{j0})`$ of squared norms
$`s_j(1+s_j)`$, since $`\mathbb E_\pi f_i(X)g_j(Y)=s_i\mathbf1_{i=j}`$
and both marginals are unchanged. On the common orthogonal complement
of the first block and the first $`j-1`$ such vectors the Rayleigh
quotient of T is at most $`s_j(1+s_j)`$, proving (6).

Suppose $`\mathrm{tr}T^5<1`$. Write $`n>0`$ for the fifth root
of the sum of the fifth powers of all negative eigenvalue magnitudes.
Put

```math
u=(\rho^5-1)/n^5,\qquad \beta=(m-\rho^3)/n^3,\qquad \delta=n/\rho.
```

Both $`u,\beta`$ are nonnegative and $`x\le\rho-1\le un^5/5`$.
The negative magnitudes have cubic sum at least $`n^3`$ and fourth
power sum at least $`n^4`$, by monotonicity of the sequence norms.
The twenty values $`p_i/n,\ i>1`$ thus have cubic sum at least
$`1+\beta`$, by (1). Let A be one plus any lower bound on their fourth
power sum and let V be one minus any lower bound on their fifth power
sum. We then have

```math
u\lt V,\qquad
 \rho^4+n^4 A\le\mathrm{tr}T^4\le\rho m
 =\rho^4+\rho\beta n^3,\qquad
 \delta\le\beta/A,\qquad n^5=\delta^5/(1-u\delta^5).
\qquad\text{(7)}
```

We always take $`A\ge1`$.

Power means initially allow

```math
A=1+20q^4,\qquad V=1-20q^5,\qquad q=((1+\beta)/20)^{1/3}.
\qquad\text{(8)}
```

Thus $`\beta<20^{2/5}-1<232/100`$. In particular

```math
n\le17/20,\qquad x\le un^5/5\le1/64,\qquad
 \tau=(x/(5n^4))^{1/4}\le(un/25)^{1/4}\le7/20 .
\qquad\text{(9)}
```

The elementary interval bounds for this step are given below.

To sharpen (8), observe that
$`g(z)=z^{3/4}(1+z^{1/4})^3`$ is concave on $`[0,1/64]`$.
Its second derivative in the interior has the sign of
$`-1+5\sqrt z+4z^{3/4}<0`$. Applying Jensen to $`s_j^4`$, whose
sum is x, and using (6), we obtain

```math
\sum_{j=1}^5(p_{16+j}/n)^3\le 5g(x/5)/n^3=5[\tau(1+n\tau)]^3 .
```

Put $`p=\min\{\tau(1+n\tau),((1+\beta)/20)^{1/3}\}`$. We can take

```math
q=((1+\beta-5p^3)/15)^{1/3},\qquad
 A=1+5p^4+15q^4,\qquad V=1-5p^5-15q^5.
\qquad\text{(10)}
```

Indeed, if the cap on the last five cubic powers is at least
$`5(1+\beta)/20`$, (10) is just (8). Otherwise apply power means
to the two groups separately. For total cubic sum $`1+\beta`$, the
lower bounds on the fourth and fifth power sums decrease as the last
five cubic powers receive more mass, up to the equal allocation.
This follows immediately by differentiating
$`5(z/5)^{j/3}+15((1+\beta-z)/15)^{j/3}`$ for $`j=4,5`$.
A larger total cubic sum cannot reduce the bounds, by scaling down.
These formulas show that for a fixed cap $`h=\tau(1+n\tau)`$,
A increases and V decreases with $`\beta`$, with the reverse
monotonicities for h at fixed $`\beta`$.

## Scalar contradiction

The spectral interval of T is contained in $`[-n,\rho]`$.
Integrate $`(\rho-\lambda)(\lambda+n)\ge0`$ against the unit constant
vector's spectral measure, with first moment $`1+x`$ and second
moment $`1+2x+c_0`$. This gives

```math
c_0\le(\rho-1)(1+n+x)-(1+n)x.
```

Using $`\rho^4\ge1+4(\rho-1)`$ and (2), (7), we deduce

```math
n^4 A\le(8+12n+12x)(\rho-1)+w^{4/3}
       +x(-6-12n+4\sqrt x+\tfrac{604}{81}w^{1/3}).
```

Finally $`w=\rho^3-1+\beta n^3\le n^3 B`$ with
$`B=\beta+\frac35u n^2`$, by concavity of the power $`3/5`$.
Dividing by $`n^4`$ and writing $`L=x/n^4=5\tau^4`$ yields

```math
A\le (8+12n+12x)un/5+B^{4/3}
       +L(-6-12n+4\sqrt{x}+\tfrac{604}{81}nB^{1/3}).
\qquad\text{(11)}
```

At fixed L, the right side is nondecreasing in $`u,n,x,\beta`$
over the range $`un/5\ge L`$. In particular one groups the two
terms involving $`12n`$ as $`12n(un/5-L)`$.

We describe the finite rational verification in verify_rank6.py.
For any interval $`\beta\in[a,b]`$ and upper bound on h, evaluate
(10) using a in place of $`\beta`$ and the upper bound in place of h.
If the cap is inactive use (8). Round q down to the nearest multiple
of $`10^{-6}`$. This gives a lower bound $`A_0`$ for A and an upper
bound $`V_0`$ for V. Exclude a box if $`V_0\le0`$.
Otherwise by (7), $`\delta\le D=b/A_0`$. In each use the checker
verifies $`y=V_0 D^5<1`$. Thus

```math
n\le D(1-y)^{-1/5}\le D(1+y/(5(1-y)))
```

by concavity of the fifth root. Round the last expression up to a
multiple of $`10^{-6}`$ for an upper bound N on n.
For (9), use (8) on the 232 intervals
$`[i/100,(i+1)/100]`$, $`0\le i\le231`$, verifying $`N\le17/20`$,
$`V_0N^5/5\le1/64`$ and $`V_0N/25\le(7/20)^4`$ on each nonexcluded
interval. This preliminary check does not use the conclusion (9).

For (11) subdivide $`[0,12/5]\times[0,7/20]`$ in
$`(\beta,\tau)`$ into boxes of widths $`1/10,1/20`$, as a cover of
the required domain. On a box $`[a,b]\times[t,v]`$ start with
$`N=17/20`$. Use (10) twice, each time bounding h by $`v(1+vN)`$
and retaining the better upper bound on n. Exclude the box whenever
$`V_0\le0`$ or $`5t^4>V_0N/5`$. Otherwise let

```math
X_0=5v^4N^4,\quad B_0=b+3V_0N^2/5,\qquad
 F_0=-6-12N+9v^2N^2+\tfrac{604}{81}NC,
```

where C bounds $`B_0^{1/3}`$ using the next grid point above the
rounded-down root. In (11) use $`x\le X_0,\ 4\sqrt x\le9v^2N^2`$
and the monotonicity just proved. The right side is at most

```math
(8+12N+12X_0)V_0N/5+B_0C+\max(5t^4F_0,5v^4F_0).
```

If this is strictly below $`A_0`$ we have a contradiction on the box.
Otherwise bisect both intervals and repeat on all four closed subboxes.
Using exact fractions and integer cube comparisons, the checker
excludes every box, with 1710 terminal rectangles. Thus (11) cannot
hold, proving the finite claim.

For bounded measurable kernels use finite product partition conditional
expectations converging in $`L^1`$, obtained for instance by refining
rectangle-simple approximations. These projections preserve the mean,
range and rank bound. A telescoping estimate with the other factors
bounded by one gives convergence of the homomorphism densities.
This proves the stated graphon case.

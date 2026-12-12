# A frequency bound at each point of a linear family

[Back to the collection overview](../README.md)


This strengthens the [every-point case](local-product.md#each-point-in-a-linear-family)
of Frankl's union-closed sets conjecture for three occurrences.

Suppose each generator has size $`k`$, each point belongs to exactly
three generators, and two distinct generators intersect in at most one
point. Under ordinary counting, including the empty union, every point
has frequency greater than $`0.526`$ for $`k\ge7`$. For $`k=6`$ the bound is $`0.503`$,
and for $`k=5`$ it is $`0.5005`$ if the incidence graph has girth at
least eight. The last two sections give the arguments with
[exact rational checks](../code/README.md#three-occurrences-at-small-sizes).
For comparison [HG26](../references.md) gives a bound of $`0.518208`$
for all $`k\ge3`$ under the stronger girth condition of at least sixteen.
We begin with the argument for $`k\ge7`$.

Use the incidence hypergraph on generator vertices, with an edge for
each point. It is linear, $`3`$-uniform and $`k`$-regular. As in the
[three-occurrence argument](three-generators.md#counting-on-the-generator-set), sample $`S`$ uniformly from the unions of
edges, including the empty union. A point is absent from the sampled
member of the original family exactly when its edge is contained in $`S`$.

## Comparing two families on disjoint pairs

Write $`\lambda=2/7`$. Let $`\mathcal B`$ be a union-closed family on a
finite ground set with a fixed list of $`m`$ disjoint pairs and $`s`$
singletons, all mutually disjoint. Let $`\mathcal C`$ contain every member
of $`\mathcal B`$ augmented by any subcollection of these $`m+s`$ sets,
including none. If $`\mathcal D`$ consists of the members of $`\mathcal B`$
containing none of the listed sets, then
```math
|\mathcal D|\le (3/4)^m 2^{-s(1-\lambda)}
      |\mathcal B|^\lambda |\mathcal C|^{1-\lambda}.             \tag{1}
```

We prove two numerical inequalities. For $`x=(x_0,x_1,x_2)\ge0`$ put
```math
L(x)=\frac{\sum x_i-(3-2\sqrt2)\min x_i}{\sqrt2}.
```
Use bitwise union $`i\vee j`$ on the two-bit representations of the indices.
For $`x,y\ge0`$ one has
```math
\sum_{r=0}^3\max_{i\vee j=r}x_i y_j\ge L(x)L(y).             \tag{2}
```
To see this, write the left side as $`M`$. By scaling and continuity
take $`x=(1,a,b)`$ and $`y=(1,c,d)`$. Then
```math
(\sum x_i)(\sum y_i)-2M
  =-1+g(a,c)+g(b,d)-|ad-bc|,
 \quad g(a,c)=a+c+ac-2\max(a,c,ac).
```
Considering the three maxima gives
$`g(a,c)\le\min(1,a)\min(1,c)`$. Thus by rearrangement the deficit is at
most $`(\min x_i)(\min y_i)`$. Since $`\delta=3-2\sqrt2`$ satisfies
$`\delta(6-\delta)=1`$, expanding $`2L(x)L(y)`$ proves (2).

For $`x,u\ge0`$ the second inequality is
```math
\sum_i x_i^{2\lambda}u_i^{1-\lambda}
   \le \frac34 L(x)^{2\lambda}
      (\sum u_i+\max u_i)^{1-\lambda}.                          \tag{3}
```
By rearranging, write the entries of $`x`$ in descending order $`a,b,c`$,
and use the same order for $`u`$. The maximum over $`u`$ with
$`\sum u_i+\max u_i=1`$ of the left side of (3), after multiplying by
$`4/3`$ and taking the power $`1/(2\lambda)`$, is
```math
F=(4/3)^{1/(2\lambda)}
     \sqrt{(h+1)w_h^2+\sum_{j>h}a_j^2},
 \quad w_h=\left(\frac{\sum_{j\le h}a_j^{2\lambda}}{h+1}
          \right)^{1/(2\lambda)},
```
where $`(a_1,a_2,a_3)=(a,b,c)`$ and $`h\in\{1,2,3\}`$ is the first
index with $`w_h\ge a_{h+1}`$, taking $`a_4=0`$.
Indeed the maximizer has its first $`h`$ entries proportional to $`w_h^2`$
and the others to $`a_j^2`$ with the same constant. To verify optimality
for positive entries, the tangent inequality for $`u^{1-\lambda}`$ at
this candidate bounds the objective above by its value there plus
a linear term. Up to a common positive factor its coefficients are
$`(a_j/w_h)^{2\lambda}`$ on the first $`h`$ entries and $`1`$ elsewhere.
The former sum to $`h+1`$ and are each at least $`1`$ since $`w_h\le a_h`$.
Their excess over $`1`$ is supported on maximal entries of the candidate.
Thus the linear term is nonpositive under the constraint. Zero entries
follow by continuity.

We show $`F\le L(x)`$. For $`h=3`$ it follows from the power mean inequality,
since $`F\le 2(a+b+c)/3\le L(x)`$. For $`h=2`$, holding $`a,b`$ fixed,
$`F`$ is convex in $`0\le c\le w_2`$ and $`L`$ is affine there. At $`c=w_2`$
the formula agrees with that for $`h=3`$. At $`c=0`$, use the power mean
of $`a,b`$ and the bound
```math
F\le \sqrt3\,(8/9)^{1/(2\lambda)}(a+b)/2\le (a+b)/\sqrt2 .
```
For $`h=1`$, holding $`a`$ fixed, $`F`$ is convex and $`L`$ affine on the
triangle $`0\le c\le b\le w_1`$. The two vertices with $`b=w_1`$ have
already been treated. At $`b=c=0`$ use
$`F=\sqrt2(2/3)^{1/(2\lambda)}a\le a/\sqrt2`$.
The numerical comparisons follow by raising to fourth powers.
This proves (3).

For a family $`D`$ of ternary words on $`m`$ coordinates, let $`C(D)`$
consist of all words obtained by overwriting any subcollection of
coordinates by $`3`$, including none. For two such families $`D,D'`$ put
$`D\vee D'=\{x\vee y:x\in D,\ y\in D'\}`$. We claim
```math
|D||D'|\le (3/4)^{2m}|D\vee D'|^{2\lambda}
                       (|C(D)||C(D')|)^{1-\lambda}.            \tag{4}
```
This is immediate at $`m=0`$. For an induction step let $`D_i`$ be the
suffixes with first symbol $`i`$, and put
```math
u_i=|C(D_i)|,\qquad
 x_i=(|D_i|/u_i^{1-\lambda})^{1/(2\lambda)}
```
with $`x_i=0`$ for an empty slice. Define $`v,y`$ likewise from $`D'`$.
The four first-symbol slices give
$`|C(D)|\ge\sum u_i+\max u_i`$. Hence by (3),
$`|D|\le(3/4)L(x)^{2\lambda}|C(D)|^{1-\lambda}`$, and likewise
for $`D'`$. The induction hypothesis on the suffixes gives
```math
|D\vee D'|\ge\sum_{r=0}^3\max_{i\vee j=r}|D_i\vee D'_j|
     \ge (3/4)^{-(m-1)/\lambda}L(x)L(y)
```
by (2). This proves (4).

Now fix the bits outside the listed pairs and singletons. Encode the
members of $`\mathcal D`$ in this slice by ternary words $`D`$, using
$`0,1,2`$ for the proper subsets of a pair in binary. All singleton
bits are absent. This slice of $`\mathcal B`$ contains $`D\vee D`$,
and the corresponding slice of $`\mathcal C`$ contains $`2^s`$ copies
of $`C(D)`$. Apply (4) with $`D'=D`$ and take square roots. Summing the
slice inequalities by Hölder proves (1).

## Removing edges of a projection

Fix an edge $`E`$ and project onto $`W=V\setminus E`$. For $`T\subseteq E`$
let $`\mathcal U_T`$ consist of all unions of the following edges on $`W`$,
including the empty union.

* Keep all original edges disjoint from $`E`$.
* For each $`i\in T`$ keep the $`k-1`$ pairs $`f\setminus\{i\}`$ for
  original edges $`f\ne E`$ through $`i`$.

Write $`N_T=|\mathcal U_T|`$. A state $`X\cup T`$ with $`X\subseteq W`$
is an original union of edges precisely when $`X\in\mathcal U_T`$
and, if $`T\ne E`$, each $`i\in T`$ has at least one of its pairs contained
in $`X`$. In particular there are $`N_E`$ states containing $`E`$.

We compare $`N_{T\setminus\{i\}}`$ with $`N_T`$ for $`i\in T`$ and
$`|T|\ge2`$. Remove the $`k-1`$ pairs from $`i`$ one at a time. Set
```math
c=(3/4)^{k-1},\quad b=2(1-\lambda)c
       \left(\frac{\lambda}{2(1-\lambda)}\right)^\lambda
       =\frac{10}{7}c\,5^{-2/7},\quad
 e=\frac{b}{14(1-b)},\quad L_0=1+9e/10.
```

Consider the removal of the pair $`\{z,t\}`$. For $`v\in\{z,t\}`$ write
$`g_v`$ for the number of other original edges through $`v`$ meeting
$`T\setminus\{i\}`$ and $`h_v`$ for the number meeting $`E\setminus T`$.
Thus $`g_v\le2`$, $`h_v\le1`$. The other edges through $`v`$ still present
before this step consist of $`g_v`$ pairs and $`k-1-g_v-h_v`$ triples.
Indeed no earlier removal affected $`v`$ by linearity. Call these edges
the alternatives at $`v`$. Removing $`v`$ from them gives mutually disjoint
sets avoiding $`z,t`$.

Write $`\mathcal U`$ for the current unions and $`\mathcal U^-`$ for the
unions after removing the pair. Write $`\mathcal C`$ for the members
of $`\mathcal U`$ containing both $`z,t`$. Let $`\mathcal B_z\subseteq
\mathcal C`$ consist of those in which every present vertex outside
$`\{z,t\}`$ belongs to a contained edge avoiding $`z`$. This family is
union-closed. Let $`\mathcal D_z`$ consist of the states in $`\mathcal C`$
with no contained alternative at $`z`$. They belong to $`\mathcal B_z`$
because then the only contained edge through $`z`$ is the pair. Adding
any alternatives at $`z`$ to a member of $`\mathcal B_z`$ keeps it in
$`\mathcal C`$. Thus (1) gives
```math
d_z=\frac{|\mathcal B_z|}{|\mathcal C|},\qquad
 \frac{|\mathcal D_z|}{|\mathcal C|}\le q_z d_z^\lambda,\qquad
 q_z=c(4/3)^{g_z+h_z}2^{-g_z(1-\lambda)}.
```
Define the corresponding quantities for $`t`$ in the same way.

From a state in $`\mathcal B_z`$, delete $`z`$ if $`t`$ has a contained
alternative and delete both otherwise. This gives an injection into
$`\mathcal U\setminus\mathcal C`$. Indeed in the latter case every
contained edge through $`t`$ equals the pair, so no other vertex loses
its support. The analogous injection from $`\mathcal B_t`$ has a common
output only when both vertices were deleted from the same input
in $`\mathcal D_z\cap\mathcal D_t`$. Also
$`\mathcal U\setminus\mathcal U^-=\mathcal D_z\cup\mathcal D_t`$.
Subtracting the same intersection in numerator and denominator can
only decrease a ratio at most one. Therefore
```math
\frac{|\mathcal U\setminus\mathcal U^-|}{|\mathcal U|}
 \le \frac{|\mathcal D_z|+|\mathcal D_t|}
           {|\mathcal C|+|\mathcal B_z|+|\mathcal B_t|}
 \le\frac{q_zd_z^\lambda+q_td_t^\lambda}{1+d_z+d_t}
 \le b\left[\frac{(q_z/c)^{7/5}+(q_t/c)^{7/5}}{2}\right]^{5/7}.
                                                               \tag{5}
```
The last inequality uses Hölder and the maximum of
$`x^\lambda/(1+x)`$ at $`x=\lambda/(1-\lambda)`$.

Write $`G=g_z+g_t`$, $`H=h_z+h_t`$. Since $`(4/3)^{7/5}<3/2`$,
```math
(q_v/c)^{7/5}\le(3/4)^{g_v}(3/2)^{h_v}
               \le 1-g_v/5+h_v/2.
```
The tangent bound in (5) yields
```math
\frac{|\mathcal U^-|}{|\mathcal U|}
   \ge (1-b)[1+e(G-5H/2)]\ge(1-b)L_0^{G-3H}.                  \tag{6}
```
For the last inequality note $`b<0.1606`$ by taking seventh powers at
$`k=7`$, so $`e<1/70`$. Thus $`L_0^G\le 1+eG`$ for $`0\le G\le4`$
by the geometric sum. Also $`L_0^{3H}\ge1+27eH/10`$ and
$`\bigl[1+e(G-5H/2)\bigr] (1+27eH/10)\ge1+eG`$ since $`H\le2`$.

For distinct $`i,j\in E`$ let $`n_{ij}`$ count vertices outside $`E`$ that
share an original edge with $`i`$ and an original edge with $`j`$. Put
$`R=(1-b)^{k-1}`$. For $`E=\{i,j,l\}`$, multiplying (6) gives
```math
N_{\{j,l\}}\ge R L_0^{n_{ij}+n_{il}}N_E,\qquad
 N_{\{l\}}\ge R L_0^{n_{jl}-3n_{ij}}N_{\{j,l\}} .
```
In the product bound for $`N_{\{l\}}/N_E`$ the exponent is
$`n_{il}+n_{jl}-2n_{ij}`$. These three exponents sum to zero as $`l`$
varies. Thus by the arithmetic-geometric mean inequality,
```math
\sum_{|T|=2} N_T\ge3RN_E,\qquad
 \sum_{|T|=1} N_T\ge3R^2N_E.                                  \tag{7}
```
Here $`R>0.349`$ since $`(1-0.1606)^6>0.349`$ and $`R`$ increases
for $`k\ge7`$. For monotonicity expand
$`-(k-1)\log(1-b)=\sum_{s\ge1}(k-1)b^s/s`$, which decreases termwise.

## Restoring the root edge

For proper $`T\subset E`$ and $`i\in T`$, the members of $`\mathcal U_T`$
containing none of the pairs from $`i`$ belong to
$`\mathcal U_{T\setminus\{i\}}`$. Their number is at most
$`c N_T^{1-\lambda}N_{T\setminus\{i\}}^\lambda`$ by (1), using the two
families in this order as $`\mathcal C,\mathcal B`$. For $`x,y\ge0`$ we have
```math
c x^{5/7} y^{2/7}\le
 \min\{0.095x+0.11y,\ 0.06x+y/3\}.
```
Both inequalities follow by weighted arithmetic-geometric means
using $`c<0.178`$ and taking seventh powers to compare the constants.

Count states $`X\cup T`$ as above, subtracting a union bound for missed
pairs. For $`|T|=2`$ use the first linear bound for both $`i\in T`$, and for
$`|T|=1`$ use the second. The three $`N_\varnothing/3`$ terms cancel
$`N_\varnothing`$. Thus the total number of states divided by $`N_E`$ is
at least
```math
1+0.81\frac{\sum_{|T|=2}N_T}{N_E}
   +0.72\frac{\sum_{|T|=1}N_T}{N_E}
 \ge 1+2.43R+2.16R^2
 > \frac{1}{1-0.526}
```
by (7). This proves the frequency bound at the point of $`E`$.

## Six points in each generator

Under the same linearity and three-occurrence assumptions, when
$`k=6`$ every point has frequency greater than $`0.503`$.

We use the disjoint-pair inequality (1) above with
$`\lambda=29/100`$. Its proof is unchanged. The two endpoint estimates
there follow from $`(8/9)^{100}<(2/3)^{29}`$ and
$`(2/3)^{50}<(1/2)^{29}`$. We also use the conditioning on present
vertices from the [local product comparison](local-product.md#conditioning-on-present-vertices).

### Five disjoint pairs

Let $`H`$ be a finite hypergraph with five distinguished disjoint pairs.
Keep all edges except the distinguished pairs, of which we keep a
variable subcollection $`A`$. Write $`\mathcal V_A`$ for the resulting
unions of edges, and $`\mathcal V`$ for the full family with all five
pairs retained. In a state $`X\in\mathcal V`$ call a distinguished pair
active if it is contained in $`X`$. Call an active pair bad if some
endpoint has no other contained edge through it, and good otherwise.
Every such other edge through the endpoint is outside the distinguished
list. Thus $`X\in\mathcal V_A`$ exactly when all its bad pairs lie in $`A`$.

Write $`u`$ for the fraction of $`\mathcal V`$ having no active pair
and $`d=|\mathcal V_\varnothing|/|\mathcal V|`$ for the fraction with
no bad pair. Let $`p_{h,j}`$ be the fraction with $`h`$ good and $`j`$ bad
pairs for $`h,j\ge0`$, $`h+j\le5`$. To state the bounds below let
$`\langle F\rangle=\sum_{h,j}p_{h,j}F(h,j)`$, and write
$`U=1_{h+j=0}`$ and $`D=1_{j=0}`$, so $`u=\langle U\rangle`$ and
$`d=\langle D\rangle`$.

The following functions have nonpositive expectation.
```math
\begin{aligned}
 D_s &=1_{h=s}\big(1_{j=1}-(5-s)D\big)                 &&(1\le s\le4),\\
 S_a &=(6-a)1_{h+j=a-1}-(3a-j)1_{h+j=a}                &&(1\le a\le4),\\
 I   &=U-0.1337-0.1214 D.
\end{aligned}
```
For $`D_s`$, in a state with a unique bad pair delete its endpoints
having no other support, deleting only one if the other has support.
No edge contained in the state except that pair is destroyed. There
are $`s`$ good pairs and no bad pairs in the result, and knowing which
of the $`5-s`$ inactive pairs to restore recovers the input. For $`S_a`$
add one of the inactive pairs from a state with $`a-1`$ active pairs.
For a given output there are at most three preimages per active pair,
corresponding to its proper subsets. A bad pair allows at most two,
since an endpoint supported only by it could not be present before
completion. Finally (1) on $`\mathcal V_\varnothing,\mathcal V`$ gives
$`u\le(3/4)^5d^\lambda\le0.1337+0.1214d`$ by weighted arithmetic-geometric
means.

We use two additional functions with out-of-range binomial coefficients
taken as zero, including negative upper indices.
```math
R_a(r)=(1-r)j\binom{5-j}{a-j}-r h\binom{4-j}{a-j-1}
        \quad(1\le a\le5),\qquad
 B=(j-0.213)\binom{5-j}{1-j}.
```
Suppose in every $`\mathcal V_A`$ each pair in $`A`$ is bad on at most
a fraction $`r`$ of its active states. Then $`\langle R_a(r)\rangle\le0`$.
Indeed sum the bad counts minus $`r`$ times the active counts over
$`|A|=a`$ and all pairs in $`A`$, dividing by $`|\mathcal V|`$. A state with
$`j`$ bad pairs belongs to $`\binom{5-j}{a-j}`$ such families. Each of its
$`h`$ good pairs is kept in $`\binom{4-j}{a-j-1}`$ of them. The expression
$`\langle B\rangle`$ counts in the same units the sum over singleton
$`A`$ of bad counts minus $`0.213|\mathcal V_A|`$.

Here is a certificate of four linear bounds. All numbers are exact.
Each row proves
```math
u-gd\le c+\sum_{a=1}^5 y_{R_a}\langle R_a(r)\rangle
                   + y_B\langle B\rangle.                    \tag{8}
```
The multipliers in the last fifteen columns are displayed in
millionths.

```
   r      g       c    D1    D2    D3    D4     S1    S2    S3   S4    R1    R2    R3  R4    R5      I     B
.533    .20    .100     0     0     0     0  76567 19204  8297 3185 34411  9118     0 206     0 426061     0
.667    1/3    .074 23262 20420 10831     0 119304 32044 14097 6725 32365 20674   987   0     0      0     0
.419   .463   -.019     0   798 13655     0 130522 28414 10484 4612     0  7341 18678   0 24384      0 89989
.533   .463    .016 44812 49377 53119 48133 104410 27529 10280 3791     0 32720  4103   0 23842      0     0
```

For verification, in each row write $`y_F`$ for each of the fifteen
multipliers after dividing by $`10^6`$, in the indicated order. Direct
substitution of the $`21`$ pairs $`0\le h\le5`$, $`0\le j\le5-h`$ gives
```math
\min_{h,j}\left[c+\sum_F y_F F(h,j)-U+gD\right]
  > (0.00020,\ 0.00384,\ 0.00076,\ 0.00104)
```
respectively in the four rows, evaluating $`R_a`$ at their indicated $`r`$.
Taking expectations and dropping the nonpositive terms proves (8).

### Two estimates for a distinguished pair

If a distinguished pair is forced active in $`\mathcal V_A`$, the
conditional product comparison tests for other supports at its
endpoints $`z,t`$ apply with those endpoints present. In particular if
each has at least $`l`$ alternative edges with at most two other vertices
and disjoint sets of other vertices at that endpoint, then the
conditional probability of the pair being bad is at most
$`1-(1-(3/4)^l)^2`$. For different numbers $`l_z,l_t`$ the bound becomes
$`1-(1-(3/4)^{l_z})(1-(3/4)^{l_t})`$. These follow by taking uniform
counting and testing the alternatives simultaneously.

For the second estimate, return to the projection $`\mathcal U_T`$ above with $`k=6`$, so that each $`i\in T`$ has five distinguished
pairs. Allow any subcollection of those five. For a retained pair
$`\{z,t\}`$ write $`h_v`$ for the number of other original edges through
$`v\in\{z,t\}`$ meeting $`E\setminus T`$, and $`g_v`$ for the number meeting
$`T\setminus\{i\}`$. By the same proof as (5) above, the
fraction of states lost on removing the pair, exactly the fraction
in which it is bad, is at most
```math
b\left[\frac{L_z+L_t}2\right]^{1-\lambda},\qquad
 b=2(1-\lambda)(3/4)^5
       \left(\frac{\lambda}{2(1-\lambda)}\right)^\lambda,
 \qquad L_v=(4/3)^{(g_v+h_v)/(1-\lambda)}2^{-g_v}.          \tag{9}
```
In fact the proof there works directly for any $`T`$ since the steps
through (5) use only the counts of available alternatives. Here
$`b<0.2126`$ and $`(4/3)^{1/(1-\lambda)}<3/2`$ by taking powers.

### From three root vertices to two

Fix $`i\in E`$. Remove the five pairs from $`i`$ one at a time from
$`\mathcal U_E`$. At a step removing $`\{z,t\}`$ put $`G=g_z+g_t`$.
We claim the fraction lost is at most
```math
0.20-0.0064G.                                               \tag{10}
```
For $`G\ge1`$ this follows from (9) since
$`L_v\le(3/4)^{g_v}`$. Indeed
```math
0.2126\left[\frac{(3/4)^{g_z}+(3/4)^{g_t}}2\right]^{71/100}
  < 0.20-0.0064G
```
for the five unordered possibilities $`(0,1),(0,2),(1,1),(1,2),(2,2)`$,
by taking hundredth powers.

Suppose $`G=0`$. Condition on the pair being active and project away
$`z,t`$. This gives uniform counting on the unions of the projected
edges, as the pair itself covers the two forced vertices. The five
other edges through $`z`$ become disjoint pairs here, since $`g_z=0`$.
Use these as the distinguished list in (8). In each of their
subcollections, every endpoint of a retained pair has at least four
other supports to test in the product comparison. Indeed it originally
had five alternatives. At most one was lost through the earlier removals
from $`i`$ by linearity. The other distinguished pairs from $`z`$ are
disjoint from the current one. Projection can only shorten the
remaining alternatives, whose sets of other vertices are disjoint.
Thus one may use $`r=0.533`$ since $`1-(1-(3/4)^4)^2<0.533`$.

In the notation of (5) above, $`d_z`$ is exactly $`d`$ in this
application. It is the fraction where all vertices outside $`\{z,t\}`$
remain supported without the edges through $`z`$. Also
$`|\mathcal D_z|/|\mathcal C|=u`$, the fraction with no alternative at
$`z`$. Thus by row one of (8),
```math
|\mathcal D_z|/|\mathcal C|\le0.10+0.20d_z.
```
The same holds for $`t`$. By the first ratio bound in (5), the fraction
lost is at most
$`(0.20+0.20d_z+0.20d_t)/(1+d_z+d_t)=0.20`$, proving (10).

Write $`E=\{i,j,l\}`$, and let $`n_{ij}`$ count the vertices outside
$`E`$ sharing an original edge with $`i`$ and one with $`j`$, as before.
Over the five steps $`G`$ sums to $`n=n_{ij}+n_{il}`$.
Multiplying the retention fractions in (10) gives
```math
N_{\{j,l\}}\ge0.8^5(1+0.008n)N_E.                         \tag{11}
```

### Restoring the one- and two-vertex states

For proper $`T\subset E`$ and $`j\in T`$, let $`M_j(T)`$ be the number of
states in $`\mathcal U_T`$ containing none of the five pairs from $`j`$.
Use (8) on these five pairs. Then $`u=M_j(T)/N_T`$ and
$`d=N_{T\setminus\{j\}}/N_T`$.

If $`|T|=1`$, each endpoint has at least three alternatives after losing
at most two edges through omitted root vertices. The same holds in
every subcollection of the five pairs, by disjointness. Thus we may
use $`r=0.667`$ by the conditional product comparison, and row two gives
```math
M_j(T)\le0.074N_T+N_\varnothing/3.                            \tag{12}
```

If $`T=\{j,l\}`$, write $`i`$ for the omitted vertex. In any subcollection
of the five pairs, for each retained pair let $`v`$ be the number of its
endpoints sharing an original edge with $`i`$. The conditional fraction
of bad states among its active states, and the fraction of bad states
among all states, are at most $`r_v,b_v`$ respectively, where
```math
(r_0,r_1,r_2)=(0.419,0.479,0.533),\qquad
 (b_0,b_1,b_2)=(0.213,0.250,0.284).
```
For $`r_v`$ use the product comparison with four alternatives at the
$`v`$ affected endpoints and five at the others. For $`b_v`$ use (9) with
$`L_z,L_t`$ bounded above by $`3/2`$ at the affected endpoints and $`1`$
elsewhere, taking hundredth powers to verify the constants.

Row four of (8) applies immediately. For row three, in any subcollection
$`A`$ and for a pair in it, let $`p`$ be its active fraction and $`q`$ its
bad fraction. Then
```math
q-0.419p\le (1-0.419/r_v)b_v\le 0.032 v,\qquad
 q-0.213\le0.038v .
```
Sum the corresponding counts as in the derivation of $`R_a,B`$, using
$`|\mathcal V_A|\le|\mathcal V|`$. Since $`v`$ sums to $`n_{ij}`$ over
the five pairs, this gives
```math
\langle R_a(0.419)\rangle\le0.032\binom4{a-1}n_{ij},
 \qquad \langle B\rangle\le0.038n_{ij}.
```
With row three's multipliers the resulting total error is at most
$`0.008725694 n_{ij}`$. Together the two rows give
```math
M_j(T)\le 0.463 N_{\{l\}}+
       \min(0.016,-0.019+0.009n_{ij})N_T.                      \tag{13}
```

Count the original states by their intersection $`T`$ with $`E`$,
subtracting at most $`\sum_{j\in T}M_j(T)`$ from $`N_T`$ for proper $`T`$.
In (12) and (13) the $`N_\varnothing`$ terms cancel its count, and the
$`N_{\{l\}}`$ coefficients cancel since $`0.074+2\cdot0.463=1`$.
For each $`T=\{j,l\}`$, its remaining contribution divided by $`N_E`$ is
at least
```math
0.8^5(1+0.008n)\max(0.968,1.038-0.009n)>\frac{503}{3\cdot497}
```
by (11). The last inequality follows by evaluating at $`n=0,7,8`$,
since the expression is concave from $`0`$ to $`7`$ and increasing
from $`8`$ onwards on nonnegative integers. Thus the total number
of states divided by $`N_E`$ exceeds $`1+503/497`$, proving the
frequency bound.

## Five points, excluding nearby six-cycles

Suppose every generator has size five, each point belongs to three
generators and the list is linear. Under ordinary counting any point
whose edge $`E`$ satisfies the following condition has frequency greater
than $`0.5005`$.

* Neither $`E`$ nor any edge meeting it lies in a triangle, meaning
  three distinct edges with three distinct pairwise intersection
  vertices.

In particular this holds at every point if the incidence graph has
girth at least eight. A triangle here is precisely a six-cycle of
the incidence graph.

### Four disjoint pairs

Use the five-pair count above on a list of four disjoint
pairs instead. As before $`u,d`$ denote the fractions with no active
pair and no bad pair respectively. Assume that in every subcollection
each retained pair is bad in at most a fraction $`r=0.533`$ of its active
states. We will also use these estimates under a restriction that
depends only on bits outside the eight endpoints. In this case require
the same bound on the restricted families.

Use $`D_s,S_a,R_a`$ from that count with five replaced by four,
including the changes from $`6-a`$ to $`5-a`$ and from
$`\binom{4-j}{a-j-1}`$ to $`\binom{3-j}{a-j-1}`$. The same arguments
give nonpositive expectations, since completing a pair and deleting
unsupported endpoints respect the restriction. For any row of the
following table one has
```math
u\le c+gd.                                                     \tag{14}
```
The last ten columns are multipliers in millionths.

```
     g       c      D1     D2     D3     S1    S2    S3     R1    R2    R3    R4
 .3775   .0711    9754      0      0 137879 35512 12458 160952     0     0 49407
 .8     -.077   127197 112612 205853  69282 21565     0      0 54386 39630 41290
 .48     .0324   39264  41131      0 121933 33130 12452  75011 42297     0 38373
 .55     .0075   59306  57039  34895 110665 30637  9615  88279 35188     0 67574
 25/39  -.025    85369  77726 100409  96013 27395  5925  77803 39808     0 91680
```

For each row let $`y_F`$ be the displayed multipliers divided by $`10^6`$.
The minimum of $`c+\sum_F y_F F(h,j)-1_{h+j=0}+g1_{j=0}`$ over the
fifteen nonnegative pairs $`h,j`$ with $`h+j\le4`$ is greater than
$`0.00007`$ by direct substitution. This proves (14).

The bound on the conditional bad fraction follows from the product
comparison whenever each endpoint has four other edges, each with at
most two other vertices, with these sets of other vertices disjoint
at that endpoint. Indeed $`1-(1-(3/4)^4)^2<0.533`$. This implication
remains valid when the restriction is increasing. The projected
admissible law conditioned on presence of a pair is obtained by an
increasing tilt of the product sample. Imposing an increasing event
on the output simply multiplies this tilt by a further increasing
indicator.

### Removing a pair

Use the projections $`\mathcal U_T`$ and counts $`N_T`$ above.
Fix $`i\in E`$ and remove its four pairs one at a time from
$`\mathcal U_E`$. We show that each step loses a fraction at most
$`0.232`$ of the current states. This implies
```math
N_{E\setminus\{i\}}\ge 0.768^4 N_E.                           \tag{15}
```

Suppose the pair removed is $`\{z,t\}`$ from the original edge
$`f=\{i,z,t\}`$. Let $`\mathcal C`$ be the current unions containing both
endpoints. Force the two endpoints present and project them away.
The projected states of $`\mathcal C`$ are exactly the unions of the
projected edges, since the pair itself covers $`z,t`$.

The other four edges through $`z`$ give four pairs, and likewise at $`t`$.
These eight pairs are disjoint. Indeed an edge other than $`f`$ through
$`z`$ or $`t`$ cannot meet $`E`$ by linearity and the triangle condition at
$`E`$. A shared endpoint between the two lists would give a triangle
through $`f`$. Moreover each endpoint $`v`$ on the list from $`z`$ has
four other supports to test for (14), with disjoint sets of other
vertices. None was previously removed from $`i`$ since $`v`$ sharing
another edge with $`i`$ would form a triangle through $`f`$. None uses
$`t`$ by the same triangle condition, so this also holds with the list
from $`t`$ entirely removed. The same applies interchanging $`z,t`$.

Work with fractions in $`\mathcal C`$. For $`v=z,t`$, let $`D_v`$ denote
the event of no active pair on the list from $`v`$, and $`B_v`$ the
event of no bad pair on that list. Equivalently $`B_v`$ means the
state is still a union when that list is removed. Put
```math
\begin{gathered}
u=\tfrac12\sum_{v=z,t}\Pr(D_v),\quad
 d=\tfrac12\sum_{v=z,t}\Pr(B_v),\\
 x=\tfrac12\big(\Pr(D_z\cap B_t)+\Pr(D_t\cap B_z)\big),\\
w=\Pr(D_z\cap D_t),\quad y=\Pr(B_z\cap B_t).
\end{gathered}
```
Removing $`\{z,t\}`$ loses $`|\mathcal C|(2u-w)`$ states. Before removal
the number of states divided by $`|\mathcal C|`$ is
```math
1+2d+y-2x.                                                    \tag{16}
```
Indeed one may omit $`z`$ and retain $`t`$ exactly on $`B_z\setminus D_t`$,
and similarly for $`t`$. Both can be omitted exactly on $`B_z\cap B_t`$
because the two pair lists have disjoint endpoints. Every state
outside $`\mathcal C`$ arises in this count, since adding the pair
brings it into $`\mathcal C`$.

Row one of (14) gives $`u\le0.0711+0.3775d`$. Applying row two with
the opposite list removed gives $`x\le-0.077d+0.8y`$ by averaging
the two applications after multiplying by the probability of the
conditioning event. We also have
```math
u-w\le0.173(1-u)+0.174(d-x).                                \tag{17}
```
For example, on the list from $`z`$, restrict to the event that some
pair from $`t`$ is active. This is a restriction outside the endpoints
of the list from $`z`$. Apply the disjoint-pair inequality (1) above at $`\lambda=0.29`$ to the families with and without
the list from $`z`$ on this restriction. The restriction is
union-closed and preserved by adding pairs, so
```math
\Pr(D_z\setminus D_t)\le
 (3/4)^4 \Pr(D_t^c)^{0.71}\Pr(B_z\setminus D_t)^{0.29}.
```
Use $`(3/4)^4 X^{0.71}Y^{0.29}\le0.173X+0.174Y`$ by weighted
arithmetic-geometric means, verified by taking hundredth powers.
Averaging with the corresponding estimate at $`t`$ gives (17).

Now
```math
\begin{aligned}
 2u-w-0.232(1+2d+y-2x)
 &\le 0.173+0.827u-0.290d+0.290x-0.232y-0.232\\
 &\le 0.2317997-0.232+(0.4638625-0.464)d\le0.
\end{aligned}
```
Here the second line uses the bounds on $`u,x`$. This proves (15).

### Restoring the root states

For proper $`T\subset E`$ let $`V_T`$ count $`X\in\mathcal U_T`$ for
which every vertex in $`T`$ has an active pair on its list. These give
exactly the original states meeting $`E`$ in $`T`$. Write $`V_j=V_{\{j\}}`$
and $`N_j=N_{\{j\}}`$.

The three lists from the vertices of $`E`$ are mutually disjoint by
the triangle condition at $`E`$. Therefore for each $`j\in T`$ we may
use (14) on the list from $`j`$ in $`\mathcal U_T`$. Every endpoint
has four other supports to test, since it meets no other list from
$`E`$. For $`T=\{j,l\}`$ we may also require some pair on the list from
$`l`$ active when applying (14) at $`j`$, an increasing restriction outside
the endpoints from $`j`$.

Of the $`N_T`$ states let $`W`$ count those with some pair from $`l`$ active.
Apply row three to the list from $`j`$ on this restriction. The count
with no bad pair from $`j`$ is exactly $`V_l`$, since we can then remove
the list from $`j`$. Row four applied to the list from $`l`$ without
restriction bounds $`W`$. We obtain
```math
V_T\ge0.9676W-0.48V_l,\qquad W\ge0.9925N_T-0.55N_j.
```
Row five on the single lists gives
```math
V_j\ge1.025N_j-(25/39)N_\varnothing.
```
Use the first two estimates in the three cyclic orders of $`j,l`$,
so each vertex of $`E`$ appears once in each role. Since
$`0.52\cdot1.025\ge0.9676\cdot0.55`$ and
$`3\cdot0.52\cdot25/39=1`$, summing gives
```math
N_\varnothing+\sum_{j\in E}V_j+\sum_{|T|=2}V_T
 \ge 0.9676\cdot0.9925\sum_{|T|=2}N_T
 \ge 3\cdot0.9676\cdot0.9925\cdot0.768^4N_E.
```
This exceeds $`(0.5005/0.4995)N_E`$ and proves the asserted frequency.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

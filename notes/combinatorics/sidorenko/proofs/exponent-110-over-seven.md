# Four entropy constructions for exponent $`110/7`$

Let $`H=H_0`$. Use rows $`0,\ldots,4`$
and columns $`5,\ldots,9`$, with $`i,j`$ adjacent if $`j-i`$ is
$`0,1`$ or $`-1`$ modulo five.

**Theorem.** For any nonnegative measurable kernel $`G`$ on a
product of probability spaces with laws $`\mu,\nu`$ and finite third
moment,

```math
\begin{aligned}
 t(C_4,G)^{183/35}
   &\le (\mathbb E G^{207/182})^{26/5}\, t(H,G),\\
 \|G^{21/22}\|_{L^{22/15}(\nu)\to L^{22/7}(\mu)}^{110/7}
   &\le t(H,G).
 \end{aligned}
\qquad\text{(1)}
```

The kernel power is pointwise. Testing with constants gives
$`t(H,G)\ge(\mathbb E G)^{110/7}`$ when $`0\le G\le1`$.
The target density exponent $`15`$ remains open.

## Squares and shared edges

Work on one finite space. Start with a law on a square, invariant
under transposition and separate row and column swaps, such that
the two rows are independent given the two columns and conversely.
All edge marginals are a common symmetric law $`\pi`$. Use its
one-vertex marginal $`\sigma`$ as reference for now. Write
$`[S]`$ for relative entropy of the tuple $`S`$ against the
corresponding product of copies of $`\sigma`$, and
$`[U\mid S]=[US]-[S]`$ for expected conditional relative entropy,
using concatenation for tuples. Thus singletons have cost zero.
Conditioning on more variables increases this cost by a conditional
mutual information. Each conditional draw below uses fresh
randomness, so if the inputs have the specified joint law, its
contribution to total relative entropy is exactly the indicated
conditional cost.

Write $`R,r,m`$ for the costs of the full square, an edge and a
pair on the same side of the square. By conditional independence
the cost of any three square vertices is

```math
q=(R+m)/2,\qquad
 \gamma=(R-m)/2=q-m .
```

A single vertex given its two neighbors therefore costs $`\gamma`$.
Attaching a square along an edge means drawing the other two
vertices from their conditional law given that edge. The first
of these costs $`q-r`$, the next $`\gamma`$.

For two squares sharing edge $`IU`$, use rows $`I,J,K`$ and
columns $`U,V,W`$, attaching the pairs $`(J,V),(K,W)`$
independently given $`I,U`$. We call this the two-square law.
It is invariant under interchanging the two pairs and under
transposition $`(I,U)(J,V)(K,W)`$. Put

```math
t=[IJK],\qquad e=[IKV],\qquad f=[JKV],\qquad s=[JKVW].
```

We use

```math
f\ge r,\qquad s\ge 2r,\qquad
 [IJKU]=2q-r=R+m-r,\qquad [IJKVW]=t+2\gamma .
\qquad\text{(2)}
```

Indeed $`JV,KW`$ are edges, and $`J,K`$ are independent given
$`I,U`$. The conditional law of $`V`$ given the rest depends
only on $`I,J`$, by square conditional independence. Likewise
$`W`$ needs only $`I,K`$. This gives the last identity and the
corresponding identity after transposition.

## Three source laws

Each source uses rows $`A,B,C,D`$ and columns $`V,W,X,Y`$.
Subscripts on costs specify the source when needed.

* **L.** Take the square $`A,D;X,Y`$. Attach $`(B,V)`$ along
  $`AX`$ and $`(C,W)`$ along $`AY`$. The permutation
  $`(B,C)(V,W)(X,Y)`$ preserves the law.
* **N.** Take the two-square law centered at $`AY`$ with pairs
  $`(B,V),(C,X)`$. Add $`W`$ as another $`V`$ given $`A,B`$,
  and $`D`$ as another $`C`$ given $`X,Y`$. We may interchange
  $`V,W`$ or $`C,D`$ separately, by the conditional independence
  used in (2). Transposition $`(A,Y)(B,X)(C,V)(D,W)`$
  also preserves this law.
* **O.** Take the square $`A,D;W,X`$. Attach $`(B,V)`$ along
  $`AX`$ and $`(C,Y)`$ along $`DW`$. This law admits
  transposition $`(A,X)(B,V)(C,Y)(D,W)`$.

The two attachments in each source are independent given the
starting variables. A square and either attachment along an edge
give the two-square law. In particular O has two such projections,
centered at $`AX`$ and $`DW`$. Their outer pairs are
$`(B,V),(D,W)`$ and $`(C,Y),(A,X)`$, respectively. We use
the symmetries of each projection even when they need not
preserve the whole source.

For the four constructions, the initial assignment lists target
vertices followed by their source labels. Each subsequent line
lists a new target vertex, the ordered input vertices, and the
conditional law in the named source. For instance $`6043`$
means the ordered tuple $`6,0,4,3`$. Each line is allowed to
ignore other previously sampled vertices.

## Construction 1

Start with $`30964`$ distributed as $`CAYVD`$ in L.

```math
\begin{array}{c|c|c}
 \text{new}&\text{input}&\text{law in L}\\\hline
 5&6043&Y\mid WADB\\
 1&3465&A\mid CDVX\\
 7&6341&V\mid WBDA\\
 8&3476&Y\mid CDWV\\
 2&768&A\mid WVY
\end{array}
```

For each of the first four lines apply the stated symmetry of L
to the marginal from the preceding step. The last line uses
the preceding marginal directly. The initial assignment supplies
edges $`39,09,06,49`$ in target notation. The lines add
$`05,45`$, then $`15,16`$, then $`17,37`$, then $`38,48`$,
then $`26,27,28`$. All have law $`\pi`$.

We verify that the cost $`K_1`$ satisfies

```math
K_1\le 5R-5r+t .
\qquad\text{(3)}
```

In L, given $`A,D`$ the two groups $`X,B,V`$ and $`Y,C,W`$
are independent. This follows by first sampling $`X,Y`$
independently given $`A,D`$. The two-square projections give
$`[ACD]=t,\ [ADV]=[ADW]=[DVX]=e`$. Hence

```math
\begin{aligned}
 [ACDYV]&=e+\gamma+q-r=R+e-r=[ADVWX],\\
 [ACDV]&=t+e-m,\\
 [ACDVX]&=t+\gamma+q-r=R+t-r.
 \end{aligned}
```

For the first line, given $`ADV`$ add $`Y`$ and then $`C`$,
or given $`ADW`$ add $`X`$ and then $`V`$. For the third line,
given $`ACD`$ add $`X`$ and then $`V`$.

The first conditional draw therefore costs
$`[ACDVX]-[ACDV]=R+m-e-r`$, by the symmetry of L.
The second costs at most $`R+t-r-e`$, as $`[CDVX]\ge[DVX]`$.
The third costs $`\gamma`$ since $`V`$ needs only $`A,B`$.
The last two together cost at most

```math
\begin{aligned}
 [X\mid BDVW]+[A\mid VWX]
 &\le [DVWX]+\gamma-[BDVW]+[A\mid DVWX]\\
 &=\gamma+[ADVWX]-[BDVW]\le\gamma+R+e-2r .
 \end{aligned}
```

Here we first exchanged the two attachments. Then $`B`$ given
$`DVWX`$ needs just $`V,X`$, and $`[BDVW]\ge[BV]=r`$.
Adding these costs to the initial one proves (3).

## Constructions 2 and 3

Use the following costs in N.

```math
b_0=[BCD],\quad b_1=[BCDY],\quad
 b_2=[BCDV],\quad b_3=[BCDVX].
```

Here $`BXY`$ has cost $`e`$ by transposing the two-square law
and $`C,D`$ are independent copies given $`X,Y`$, even with
$`B`$ present. Thus

```math
[BCDXY]_{\rm N}=e+2\gamma .
\qquad\text{(4)}
```

**Construction 2.** Start with $`30958`$ distributed as
$`YXDCB`$ in N.

```math
\begin{array}{c|c|c}
 \text{new}&\text{input}&\text{law in N}\\\hline
 4&958&A\mid WVX\\
 6&3085&C\mid YXBD\\
 1&3658&X\mid YDCB\\
 7&3186&C\mid YXBD\\
 2&768&A\mid WVX
\end{array}
```

The first and last inputs use transposition and, if necessary,
exchange of $`V,W`$. For $`6`$ use the initial assignment with
$`C,D`$ exchanged. For $`1`$ exchange $`C,D`$ in the output
and input of the preceding line. For $`7`$ use the preceding
marginal directly. The initial edges are $`39,38,09,05`$.
The required edges from the five lines are $`49,45,48`$, then
$`06`$, then $`16,15`$, then $`37,17`$, then $`27,26,28`$.

The two draws of $`A`$ cost $`b_1-b_0`$ each by transposition.
The two draws of $`C`$ cost $`\gamma`$ each. By (4) the draw
of $`X`$ costs $`e+2\gamma-b_1`$. Hence the total cost is

```math
K_2=2e+6\gamma+b_1-2b_0.
\qquad\text{(5)}
```

**Construction 3.** Start with $`04965`$ distributed as
$`DAXYW`$ in O.

```math
\begin{array}{c|c|c|c}
 \text{new}&\text{input}&\text{source}&\text{law}\\\hline
 1&4659&{\rm O}&X\mid YADC\\
 7&1469&{\rm N}&C\mid XWDB\\
 2&4769&{\rm N}&X\mid WDCB\\
 8&2479&{\rm O}&D\mid YXCA\\
 3&879&{\rm O}&A\mid XWV
\end{array}
```

For $`1`$ the input $`AYWX`$ becomes $`YADC`$ by transposition
and exchange of the two pairs in the projection centered at $`DW`$.
For $`7`$ the input $`XYAC`$ consists of the two outer edges
$`XA,YC`$ of that projection. These have the joint law of the
outer edges $`XD,WB`$ in N, using its swaps. For $`2`$
exchange $`C,D`$ in the preceding marginal. For $`8`$ the input
$`XWDB`$ uses the same two outer edges in N and hence has
law $`YXCA`$ in O. Finally $`DCA`$ in the projection centered
at $`DW`$ has the law of $`XWV`$ in the projection centered
at $`AX`$, by transposing the two-square law.
The initial edges are $`09,06,05,49,45`$. The five lines supply
$`16,15`$, then $`17`$, then $`27,26`$, then $`28,48`$,
then $`38,37,39`$.

The initial cost is $`R+q-r`$, adding $`Y`$ given $`DW`$
to the square $`A,D;W,X`$. The first draw costs $`\gamma`$
by (2), since $`X`$ is an outer column of the projection centered
at $`DW`$. The next two draws cost $`b_3-s,b_3-b_2`$,
respectively. The last two cost $`t+2\gamma-s`$ and
$`R+m-r-t`$ by (2). Summing gives

```math
K_3=4R-2r+2b_3-2s-b_2 .
\qquad\text{(6)}
```

**A combined bound.** In N put $`h=[CDVY]`$. Then

```math
[BCDVXY]=t+3\gamma,\qquad [BCDVY]=h+\gamma .
```

Indeed $`BCVXY`$ is the two-square law with the central row
omitted, and $`D`$ given the other five needs just $`X,Y`$.
For the second identity $`B`$ given $`CDVY`$ needs just $`V,Y`$
by the two-square law, with $`W`$ omitted. Consequently

```math
\begin{aligned}
 b_1+b_3&\le t+3\gamma+b_0,\\
 b_3+h+\gamma&\le t+3\gamma+b_2,\\
 h&\ge q+m,\qquad b_1\ge q+r .
 \end{aligned}
```

The first two inequalities use conditional mutual information of
$`Y`$ with $`VX`$ given $`BCD`$ and with $`X`$ given $`BCDV`$.
The last two use $`[CDY]=q,\ [VY]=m,\ [BY]=r`$.
Taking the first two bounds twice each and subtracting the lower
bounds on $`2h+b_1`$ gives

```math
b_1-2b_0+4b_3-2b_2
 \le 4t+10\gamma-2m-3q-r .
```

Thus (5), (6) and $`s\ge2r`$ give

```math
K_2+2K_3\le\tfrac{29}2R-\tfrac{23}2m-13r+2e+4t .
\qquad\text{(7)}
```

## Construction 4

Start with $`09356`$ distributed as $`WDYAC`$ in O.

```math
\begin{array}{c|c|c}
 \text{new}&\text{input}&\text{law in O}\\\hline
 2&3956&V\mid XDCA\\
 8&3295&A\mid XVDC\\
 4&958&A\mid XWV\\
 1&6523&D\mid XYBA\\
 7&231&D\mid YWX
\end{array}
```

For $`2`$, the input $`YDAC`$ becomes $`XDCA`$ by exchanging
the two pairs in the projection centered at $`DW`$.
For $`8`$ use the preceding marginal directly. For $`4`$ use
$`DCA`$ as in construction 3. For $`1`$ the input $`ACVX`$
from the step adding $`2`$ becomes $`XYBA`$ by the transposition
of O. Finally $`BAD`$ from the step adding $`1`$ becomes
$`YWX`$ by transposing the two-square law from the projection
centered at $`AX`$ to the one centered at $`DW`$.
The initial edges are $`09,05,06,39`$. The lines supply
$`26`$, then $`38,28`$, then $`49,45,48`$, then $`16,15`$,
then $`27,37,17`$.

In O put $`l=[CDVX]`$. The initial assignment costs $`R+q-r`$.
The first draw costs $`q-r`$, since $`V`$ needs just $`AX`$.
The second costs $`R+t-r-l`$, since starting from $`ACD`$
of cost $`t`$, one can add $`X`$ at cost $`\gamma`$, then
$`V`$ at cost $`q-r`$. The third and fifth draws each cost
$`R+m-r-t`$ by (2).

For the fourth draw,

```math
[ABDXY]=R+e-r,\qquad [ABXY]=f+q-r .
```

Indeed $`B`$ needs just $`A,X`$ and costs $`q-r`$. Also
$`[AXY]=f,\ [ADY]=e`$ in the projection centered at $`DW`$.
Since $`X`$ needs just $`A,D`$ in that projection, we obtain
the identities. Thus this draw costs $`\gamma+e-f`$, and

```math
K_4=\tfrac{11}2R-5r+\tfrac52m-t-l+e-f .
\qquad\text{(8)}
```

We need two lower bounds on $`l`$. The projections at $`AX`$
and $`DW`$ give $`[DVX]=[CDX]=e`$, so $`l\ge2e-r`$.
For the other bound use

```math
[CDVXY]+[CXY]\ge [CVXY]+[CDXY].
```

Here $`Y`$ given $`C,D,V,X`$ needs just $`C,D`$, since
$`(C,Y)`$ was attached along $`DW`$ and $`Y`$ is independent
of $`W`$ given $`C,D`$ in that square. Thus the first and last
costs are $`l+\gamma,e+\gamma`$, respectively. Also
$`[CXY]=f`$ and $`[CVXY]\ge[CY]+[VX]=r+m`$, proving
$`l\ge r+m+e-f`$.
Substituting the two bounds in (8) and using $`f\ge r`$ gives

```math
\begin{aligned}
 K_4&\le\tfrac{11}2R-5r+\tfrac52m-t-e,\\
 K_4&\le\tfrac{11}2R-6r+\tfrac32m-t .
 \end{aligned}
\qquad\text{(9)}
```

## Combining the constructions

Each construction has all fifteen edge marginals $`\pi`$.
The best cost $`K`$ satisfies

```math
35K\le 7K_1+3(K_2+2K_3)+19K_4
      \le 183R-182r .
\qquad\text{(10)}
```

For the last inequality use (3), (7) and respectively six and
thirteen copies of the bounds in (9). All $`m,t,e`$ terms cancel.

## Densities

Return to a positive reference probability law on the finite
space. Use subscript zero for relative entropy against its
products and let $`a`$ be the relative entropy of $`\sigma`$
against this law. Changing the reference adds $`a`$ per vertex,
since all vertices have law $`\sigma`$. Hence (10) becomes

```math
35K_0\le183R_0-182r_0-18a.
\qquad\text{(11)}
```

For a positive symmetric kernel $`L_0`$, put
$`j=\mathbb E_\pi\log L_0`$. Jensen applied to the chosen
construction gives $`\log t(H,L_0)\ge15j-K_0`$.
Take the square law proportional to the product of $`L_0`$
on its four edges. It meets all the square assumptions and has
$`R_0=4j-\log t(C_4,L_0)`$. Jensen on the edge law gives
$`r_0\ge(207/182)j-\log\mathbb E L_0^{207/182}`$.
Substitution in (11) proves the first inequality in (1) for
$`L_0`$.

Alternatively prescribe any positive symmetric edge law $`\pi`$
and minimize $`R_0`$ over laws with the four prescribed edge
marginals. Sampling one row, then two independent columns
conditional on that row, then another row conditional on those
columns gives a feasible law of cost at most $`4r_0-4a`$.
Indeed the first three vertices cost $`2r_0-a`$, and the two
columns together cost at least $`2a`$, which must be subtracted
when doubling the three-vertex cost. A minimizer exists by
compactness and is unique by strict convexity, hence invariant
under the square symmetries. Its rows are conditionally independent
given the columns, since resampling them independently with their
conditional marginals preserves all four edge laws and removes
their conditional mutual information. Likewise for the columns.
Therefore (11) gives

```math
\log t(H,L_0)\ge 15j-\tfrac{110}7 r_0+\tfrac{150}7 a .
```

Take any positive $`h`$ of $`L^{22/15}`$ norm one and let $`\pi`$
have density $`L_0(x,y)^{21/22} h(x) h(y)/Z`$, with $`Z`$
its normalizing integral. Jensen yields
$`\mathbb E_\pi\log(h(x)h(y))\le(30/22)a`$.
Thus $`(110/7)\log Z\le\log t(H,L_0)`$.

For finite positive rectangular $`G`$, take the reference law
$`\mu\otimes\nu`$ and symmetric kernel

```math
L_0((x,y),(u,v))=G(x,v)G(u,y).
```

Both graph densities and the moment in (1) for $`L_0`$ are
the squares of those for $`G`$, by separating the coordinates
and using invariance of both graphs under exchanging sides.
Taking $`h(x,y)=f(x)g(y)`$ for positive $`f,g`$ of $`L^{22/15}`$
norm one gives $`Z=(\int G^{21/22} f g\,d\mu\,d\nu)^2`$.
The supremum gives (1) by positivity and duality.

Zero entries follow by continuity. For general probability spaces
use finite product partition approximations converging in $`L^3`$.
Both graph densities converge by telescoping and Hölder at each
vertex. The kernel powers $`G^{21/22}`$ converge in $`L^{22/7}`$
by Hölder continuity, and this norm bounds the displayed operator
norm by Hölder.

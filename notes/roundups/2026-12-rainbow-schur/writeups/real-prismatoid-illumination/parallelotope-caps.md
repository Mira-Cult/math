# Exact illumination for prismatoids with parallelotope caps

Let $A,B$ be full-dimensional parallelotopes in $\mathbb R^m$, and let

$$
K=\operatorname{conv}((A,1)\cup(B,0))\subset\mathbb R^{m+1},\qquad m\ge1.
$$

Write $I(K)$ for the minimum number of real directions illuminating its boundary in the following sense: a vector illuminates a boundary point when a small positive step along that vector enters the interior. We prove:
1. $I(K)=2^{m+1}$ exactly when the caps are translates. Otherwise $I(K)\le 3\cdot 2^{m-1}$, and the latter bound is sharp in this class.
2. If the caps are axis-parallel boxes with side lengths $a_i,b_i>0$, then

$$
I(K)=2^{|\{i:b_i\le a_i\}|}+2^{|\{i:a_i\le b_i\}|}.
$$

3. In dimension three ($m=2$), each cap requires exactly $1,2,$ or $4$ directions, determined below; the possible totals are exactly $4,5,6,8$.
The axis alignment may be in any common invertible affine coordinate system. This is not a proof of the universal illumination conjecture. Aiger–Har-Peled–Žužić [arXiv:2611.32334v3, Theorem 1.1](https://arxiv.org/html/2611.32334v3) report universal $8$ in dimension three. Schejter [Hexagon 2612.01032v1](https://hexagonmath.org/2612.01032v1) reports a general $2^d-1$ bound for nonparallelotope polytopes with at most $2^d+1$ vertices, which subsumes mere strictness for these prismatoids. The quantitative savings, exact cap thresholds and face criterion below are separate.

## Reduce to one cap

A direction illuminating a top vertex must have strictly negative height component and one illuminating a bottom vertex strictly positive height component. Rescale it to $(d,-1)$ or $(d,1)$ accordingly. In any polytope, covering every vertex by illuminating directions suffices: for any convex combination with a positive weight at an illuminated vertex, add the same direction scaled by that weight and by its entering step. The result is a convex combination with a positive interior contribution and so is interior. All vertices of $K$ are the cap vertices, so the exact total is the sum of the two individual cap-covering numbers.

To test the top cap, apply an affine map in the horizontal coordinates so $A=[0,1]^m$, leaving $B$ expressed in those same coordinates. At a corner $v\in\{0,1\}^m$, put

$$
T_v=\{z:(2v_i-1)z_i\le0\text{ for every }i\}.
$$

The top slice at height $1-\epsilon$ is $(1-\epsilon)A+\epsilon B$. For $0<\epsilon<1$ its interior in $\mathbb R^m$ is the relative horizontal section of $\operatorname{int}K$. To see the converse of the immediate inclusion, a supporting hyperplane of $K$ at a boundary point with $0<z<1$ must have nonzero horizontal component; otherwise it would support only a top or bottom face. That horizontal component defines a supporting inequality of the slice and excludes a horizontally interior point. Also the slice interior is $(1-\epsilon)\operatorname{int} A+\epsilon B$, by the interior-of-sum rule for full-dimensional compact convex sets (alternatively perturb a point inside the slice slightly past itself from a fixed point of $(1-\epsilon)\operatorname{int}A+\epsilon B$ and take the resulting strict convex combination). Thus the exact criterion is

$$
(d,-1)\text{ illuminates }(v,1)
 \quad\Longleftrightarrow\quad
 d\in B-v+\operatorname{int}T_v. \tag{1}
$$

For necessity write $v+\epsilon d=(1-\epsilon)a+\epsilon b$ with $a\in\operatorname{int}A,b\in B$. Then $d+v-b=((1-\epsilon)/\epsilon)(a-v)\in\operatorname{int}T_v$. For sufficiency choose such a $b$ in (1) and take $a=v+(\epsilon/(1-\epsilon))(d+v-b)\in\operatorname{int}A$ for small positive $\epsilon$. The same formula, with caps reversed, tests the bottom cap.

## Whole-face sharing and exact box formula

Let $J\subseteq[m]$ be the free coordinates of one top cube face, all other coordinates being fixed. A single direction illuminates every vertex of this face **iff** $\pi_J B$ contains a translate of the closed unit $|J|$-cube in its interior (for $J=\varnothing$, the single vertex is always illuminable). For necessity, for any nonzero vector $u\in\mathbb R^J$ choose a face vertex maximizing $u\cdot v_J$. Using (1), its witness $b\in B$ has

$$
h_{\pi_J B}(u)\ge u\cdot b_J > u\cdot(d_J+v_J)=h_{d_J+[0,1]^J}(u).
$$

Here $h_C(u)=\sup_{z\in C}u\cdot z$; each nonzero component gives a strict contribution due to the outward orthant. The strict support inequality for every nonzero vector gives containment in the interior, by separation (or compactness on the direction sphere). Conversely, if the translated cube is in the interior, for each vertex choose some $b_J$ from $\pi_J B$ just outward from its translated value in every free coordinate, and choose a preimage $b\in B$. One choice of $d_i$ large into the common tangent direction in each fixed coordinate works with every one of these finitely many witnesses. Then (1) holds for each face vertex. In particular any width $>1$ in coordinate $i$ allows every edge parallel to $i$ to be paired, using at most $2^{m-1}$ directions on that cap. More generally the face criterion yields a bound $2^{m-|J|}$ on that cap.

Conversely if one direction illuminates two vertices differing in any coordinate $i$, (1) for their individual witnesses gives $b_i^{(0)}<d_i<d_i+1<b_i^{(1)}$; the width is $>1$. If all standardized widths of $B$ are $\le1$, each direction covers at most one vertex and the top cap number is $2^m$. For axis-parallel boxes let $J=\{i:b_i>a_i\}$ after normalization. The projection of $B$ to $J$ admits the strict cube containment, and all bits outside $J$ distinguish directions by the preceding necessity. Thus the cap needs exactly $2^{m-|J|}$; reversing caps proves the sum formula. Width equal to one is correctly on the nonsharing side.

## Global rigidity, sharp gap, and the three-dimensional list

In normalized top coordinates write $B=b+T[0,1]^m$ with invertible real $T$. The top cap needs $2^m$ exactly if $\|T\|_{\infty\to\infty}\le1$ (maximum absolute row sum); for bottom the condition is $\|T^{-1}\|_{\infty\to\infty}\le1$. Together these mean $T$ is a linear isometry of the $\ell_\infty$ cube, so it is a signed permutation: it maps facets of the centered cube to facets and therefore maps the dual coordinate facet normals to signed coordinate normals. Hence the caps are translates. Conversely translates give both maximal cap numbers and make $K$ an affine image of a cube. If either norm exceeds one, the respective cap requires at most $2^{m-1}$, giving $3\cdot2^{m-1}$ for a nonparallelotope. This bound is attained by boxes with $b_1>a_1$ and all other sides equal. These are not parallelotopes: any two parallel facets in a parallelotope are translates, whereas these opposite caps are not.

When $m=2$, a top cap has number 1 iff $B$ contains a translate of $A$ in its interior (use the full face criterion). Failing that, it has number 2 if some opposite width is $>1$, by parallel-edge pairing, and number 4 otherwise. The same holds on reversal. If the top cap has number 1, the bottom one has number 4: after normalizing $B$ to a unit box, all widths of a strictly contained translate of $A$ are $<1$. Thus the only sums are $4$ (two and two), $5$ (one and four), $6$ (two and four), and $8$ (four and four). Examples with $A=[0,1]^2$ are respectively $B=T[0,1]^2$ with $T=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$, $T=2I$, $T=\operatorname{diag}(2,1)$, and $T=I$. For the shear in the first example each cap sees one opposite standardized width 2 and another exactly 1, blocking the full-face share on both.

## Optional exact rational decision interface

For arbitrary rational full-dimensional caps in these hypotheses and a chosen set $S$ of vertices of one cap, (1) is a finite rational feasibility test: use variables $d$, one $b^v\in B$ per $v\in S$, and a common $\eta>0$ with

$$
(2v_i-1)(b^v_i-d_i-v_i)\ge\eta \quad (v\in S,\ i\in[m]).
$$

Parametrize $b^v$ in $b+T[0,1]^m$. One may bound $0\le\eta\le1$ and maximize it, with rational linear programming deciding strict positivity exactly. Enumerate all subsets $S$ and solve finite set cover on admitted sets independently on each cap. This gives a deterministic finite exact algorithm, doubly exponential in the ambient dimension by naive enumeration and polynomial bit overhead per tested subset, not a claimed efficient method for general convex bodies.

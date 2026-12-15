# Non-face sharing and sharp Helly witnesses in a parallelotope cap

Let the upper cap be $A=[0,1]^m$ at height 1 and the opposite cap $B\subset\mathbb R^m$ a full-dimensional compact convex set at height 0. Use the [same illumination convention](parallelotope-caps.md). At a cube corner $v$ write $N_A(v)$ for its **outward** coordinate orthant and $T_v$ for the inward orthant. Thus $u\in N_A(v)$ exactly when $(2v_i-1)u_i\ge0$ for all $i$. A horizontal drift $d$ with downward component normalized to $-1$ illuminates $v$ exactly when

$$
d+v\in B+\operatorname{int}T_v. \tag{1}
$$

This is separate from the prior exact formula for entire coordinate faces. Here $S$ can be any nonempty subset of the cube vertices.

## Single pairs and the exact balanced-normal criterion

For two distinct corners $v,w$, put $J=\{i:v_i\ne w_i\}$. There is a shared direction exactly when there are $b^v,b^w\in B$ with

$$
(w_i-v_i)(b_i^w-b_i^v)>1\quad(i\in J). \tag{2}
$$

Indeed, if $v_i=0,w_i=1$, (1) requires $b_i^v<d_i<b_i^w-1$, and the other orientation reverses roles. If the coordinate values agree, a sufficiently large inward $d_i$ of the common sign works for both witnesses. The choice of the intervals in each distinct coordinate is independent once the witnesses are fixed. Thus (2) is a single open-orthant intersection condition on a coordinate projection of $B-B$, not just comparison of individual widths.

Now let $B$ be a polytope. Write $h_C(u)=\max_{z\in C}u\cdot z$ for its support function. A family $S$ cannot share a direction **iff** there are $1\le k\le m+1$, corners $v_1,\dots,v_k$ in $S$ (repetitions allowed), and nonzero outward normals $u_i\in N_A(v_i)$ such that

$$
\sum_{i=1}^k u_i=0,\qquad
 \sum_{i=1}^k h_B(u_i)\le\sum_{i=1}^k h_A(u_i). \tag{3}
$$

If such normals exist then (1) implies $u_i\cdot d<h_B(u_i)-h_A(u_i)$ for each $i$, so summing gives $0<0$ or $0<$ a nonpositive number. This implication holds for any compact convex $B$.

For the converse with polytopal $B$, the exact inequalities for (1) are

$$
u\cdot d<h_B(u)-h_A(u)\quad(0\ne u\in N_A(v)).
$$

Indeed $B+\operatorname{int}T_v=\operatorname{int}(B+T_v)$: one inclusion is immediate, and for an interior point of $B+T_v$, extend slightly beyond it from a fixed point of $B+\operatorname{int}T_v$ and use a strict convex combination. The closed set $B+T_v$ has finite support exactly in $N_A(v)$; the characterization of its interior by strict inequalities follows from separation. Also $h_A(u)=u\cdot v$ there. Refine each relevant normal orthant by the normal fan of $B$. On each resulting closed polyhedral cone the right side is linear, so it suffices to impose strict inequalities on a finite list of nonzero generating rays. These cones are pointed because they lie in a coordinate orthant.

Normalize the finite strict system by maximizing $\delta$ subject to $u_r\cdot d+\delta\le c_r=h_B(u_r)-h_A(u_r)$ for all rays $r$. The primal has feasible points with $d=0,\delta$ sufficiently negative. If the strict system has no solution, this LP is bounded above with maximum at most zero. Linear-programming duality gives a minimizer of $\sum_r\lambda_r c_r$ over

$$
\lambda_r\ge0,\qquad \sum_r\lambda_r u_r=0,\qquad\sum_r\lambda_r=1
$$

with value at most zero. This is a nonempty compact balance polytope; take a vertex minimizer. If more than $m+1$ coefficients were positive, their column vectors $(u_r,1)\in\mathbb R^{m+1}$ would be dependent; a small perturbation in either direction in that dependency keeps all coefficients nonnegative and all equalities, contradicting extremality. So there are at most $m+1$ nonzero coefficients. Absorb their positive sizes into their corresponding rays by support homogeneity to obtain (3). The support bound uses only the normalized balance equations, not an additional cost equation. The result is a strict-feasibility alternative (zero cost is a valid obstruction).

## Sharp order four with two parallelotope caps

For $m=3$, take

$$
p_1=(19/20,-1/10,-17/20),\qquad
 p_2=(-1/10,19/20,-17/20),\qquad
 p_3=-(p_1+p_2)/2=(-17/40,-17/40,17/20),
$$

and $B=\operatorname{conv}\{\pm p_1,\pm p_2\}+[-1/100,1/100](1,1,1)$.
The first summand is a parallelogram in the zero-sum plane; adding the independent transverse interval makes $B$ a genuine parallelotope. The three $p_i$ belong to $B$.

Set $S=\{0,e_1,e_2,e_3\}$. With $d=(-3/40,-3/40,-7/40)$, the witnesses $b^{e_i}=p_i$ prove simultaneous illumination of all three $e_i$: the $i$-th coordinate is strictly larger than $d_i+1$ and the others are strictly smaller than $d_\ell$. If $e_j$ is removed, replace $d_j$ by 2 and use $p_j$ for the origin, retaining the other $p_i$ witnesses. This proves that every three corners of $S$ share. But the simultaneous constraints on $e_1,e_2,e_3$ require

$$
\sum_i d_i < (96+96+86)/100-3=-22/100,
$$

whereas the origin requires $\sum_i d_i>\min_B\sum_i b_i=-3/100$. Thus the four cannot share. In (3) the normals are explicitly $e_1,e_2,e_3,-(1,1,1)$, with support slack $-19/100$. No witness with at most three normals can obstruct these corners because the corresponding at most three corners do share.

Also $\{e_1,e_2,e_3\}$ shares but is not contained in any shareable **coordinate face**: its smallest coordinate face is the whole cube, already blocked by $S$. Comparing only widths would not detect the obstruction: the axis-parallel box with the same widths as $B$ strictly contains a translated unit cube, and all its opposite cap vertices share. In every $m>3$, take the product of this $B$ with any full-dimensional $(m-3)$-dimensional box and append zero coordinates to these corners; the certificates transfer by choosing large inward drift on those coordinates.

## Sharp order $m+1$ with two parallelotopes in every cap dimension

For every $m\ge2$, set $M=1-1/(4m)$, $h=1/(100m)$, and take

$$
B=\left\{b: |b_i|\le M\ (i<m),\
 \left|b_m+\frac{\sum_{i<m}b_i}{m-1}\right|\le h\right\}.
$$

This is an invertible shear of a box onto a full-dimensional parallelotope. Let $S=\{0,e_1,\dots,e_m\}$ and choose $d_i=-1/(2m)$ for $i<m$ and $d_m=-3/(10m)$.

For $i<m$, take $p_i$ with coordinate $i$ equal to $M$, all other first $m-1$ coordinates equal to $-3/(5m)$, and last coordinate equal to minus the average of its first $m-1$ coordinates. For $p_m$ take the first $m-1$ coordinates all equal to $-M$, and the last $M$. These witnesses are in $B$. Each $p_i$ has $i$-th coordinate strictly exceeding $d_i+1$ and all other coordinates strictly smaller than $d_\ell$. The only less immediate inequality is the last coordinate of $p_i$ for $i<m$, since

$$
\frac{M-(m-2)3/(5m)}{m-1}
 =\frac{2/5+19/(20m)}{m-1}>\frac{3}{10m}.
$$

Thus all $e_i$'s share. If $e_j$ is omitted, increase $d_j$ to 2 and use $p_j$ for the origin, retaining the other witnesses. Every proper subset of $S$ shares.

Let $w=(1,\dots,1,m-1)$. To illuminate the origin, (1) gives $w\cdot d>\min_B w\cdot b=-(m-1)h$. But illuminating all $e_i$'s gives $d_i<M-1$ for $i<m$ and $d_m<M+h-1$; hence

$$
w\cdot d<2(m-1)(M-1)+(m-1)h<-(m-1)h.
$$

Therefore all $m+1$ corners cannot share. Equivalently the normals $e_1,\ldots,e_{m-1},(m-1)e_m,-w$ are an explicit certificate in (3). Its cost is $2(m-1)(M-1+h)<0$. No witness with fewer normals can obstruct this $S$, since their at most $m$ chosen corners would share. Thus both bounds are sharply attained for genuine parallelotope caps in every cap dimension $m\ge2$, not just for a truncated box or a degenerate thin section.

Again the sharing family $\{e_1,\dots,e_m\}$ is not contained in any shareable coordinate face, and every coordinate width of $B$ is greater than one. The box with those same widths can share the entire cap, while this shear cannot. This supplies concrete failures of pair compatibility, coordinate-width tests and reduction to shareable faces for arbitrary families of corners.

# When the supremum is a maximum

Use the [same model, notation and uniform layer estimate](swept-cones.md). The following existence arguments need no arithmetic assumption on the finite polygonal geometry. Algebraic data enter only in the exact representation and approximation statements.

## 1. A compact relaxation with the same positive value

Assume positive feasibility. In $D=[-2R,2R]^2\times S^1$, with pose metric $\Delta$ as in the grid theorem, let $\mathcal A$ consist of the **compact connected** subsets containing $g_0,g_1$. Put $F(A)=\operatorname{area}(U_A)$. Then

$$\mathrm{OPT}=\max_{A\in\mathcal A} F(A). \tag{1}$$

This is not yet attainment by a continuous motion. The distinction is between a connected set and a path.

**Proof.** Nonempty compact sets in $D$ are sequentially compact in the Hausdorff metric. For completeness, their distance functions are 1-Lipschitz and bounded. Diagonal selection on a countable dense set and approximation by finite nets yield a uniformly convergent subsequence. Its limit is the distance to its zero set: for each test point take a convergent subsequence of closest points, and use the Lipschitz bound for the reverse inequality. Uniform convergence of these functions is Hausdorff convergence, by testing on the two sets and using the triangle inequality. The limit retains the endpoints. A separation of the limit into two nonempty compact pieces would yield disjoint open neighborhoods meeting and covering every sufficiently late set, contradicting connectedness.

For Hausdorff distance $\delta$ between $A,A'$ with $0<\delta\le 5R$, a point $x$ of $U_A\setminus U_{A'}$ has $d_A(x)\le\delta$: take a failing pose in $A'$ and one within $\delta$ in $A$. The point lies in $B$, so its displacement is at most $\delta$. The uniform layer estimate with $s=\delta/5$ bounds this loss by $C\delta/5$. Swapping the two sets gives

$$|F(A)-F(A')|\le C\delta/5.$$

Thus the maximum exists. A feasible motion has its image in $\mathcal A$, giving one inequality in (1). Conversely, in any $A\in\mathcal A$ the points reachable from $g_0$ by finite chains of jumps $<\eta$ in $A$ form a nonempty relatively open and closed subset, hence all of $A$. Visit a finite $\eta$-net and end at $g_1$ using such chains. For $\eta<R$, connect successive points by the normalized chord interpolation of the grid theorem. The image stays in $D$ and is within Hausdorff distance $\eta$ of $A$. For a maximizing $A$ and sufficiently small $\eta$, the interpolated motion's full inverse intersection has positive area and works as an actual body. This proves (1). $\square$

In particular an exact maximizer exists if and only if **some** maximizing $A$ has $g_0,g_1$ joined by a path in $\{g:gU_A\subseteq W\}$. In the forward direction use the maximizing motion's image. In the reverse direction use $U_A$ itself. This is a criterion, not a decision procedure for arbitrary polygons.

## 2. Convex rooms and point contacts

**Theorem.** If every component of $\operatorname{int}W$ is convex, every positive instance attains its unrestricted compact-body maximum by a finite union of compact convex sets. Each such open room has polygonal closure: the finite subdivision expresses that closure as a finite union of closed triangles, hence, by convexity, as the hull of their vertices. Different open rooms may touch at their boundaries; isolated segments or points may also be present. If instead every component of $W$ is convex, the **connected** compact-body problem also attains its maximum whenever feasible. With algebraic data, in this latter case there is a certified approximation by a single convex polygon in the positive connected problem.

**Proof.** Take a maximizer $A$ in (1). For every open room $E$, a connected component of $\operatorname{int} W$, put

$$K_E=\bigcap_{g\in A}g^{-1}\overline E,\qquad K=\bigcup_E K_E.$$

Each nonempty $K_E$ is compact convex; there are only finitely many rooms. Every interior point $x$ of $U_A$ has $Ax=\{gx:g\in A\}$ connected and contained in $\operatorname{int} W$, so it belongs to one room throughout. Thus $\operatorname{int} U_A\subseteq K\subseteq U_A$, and $K$ attains the relaxed area since the discarded boundary has zero area. We can discard all $K_E$ of zero area as well.

We need one translation at each rotation carrying **all** retained pieces into their respective rooms' closures. Write each $\overline E$ by finitely many half-planes $n\cdot y\le b$. For rotation $u$ the feasible translations form the polytope $T(u)$ with rows

$$n\cdot p\le b-\max_{x\in K_E} n\cdot(ux).$$

The normals are fixed; each right side depends continuously on $u$, by compactness. The rotation projection of $A$ is compact and connected, so contains a closed arc $I$ between the endpoint rotations (possibly a singleton). Indeed, omit any missing point and work in an interval, or take either arc if the projection is the whole circle. On $I$, $T(u)$ is nonempty because $A$ supplies a pose, and it is uniformly bounded by tracking one point of $K$.

The unique point $p(u)$ of $T(u)$ of least Euclidean norm varies continuously. To see this, take $u_j\to u$ and a convergent subsequence $p(u_j)\to q$. Then $q\in T(u)$. For any $p\in T(u)$ and $0<t<1$, the vectors

$$p(u_j)+t(p-q)$$

are feasible at $u_j$ for large $j$ along this subsequence. For a row tight at $q$, the added vector has nonpositive scalar product with its normal. For any other row, the limit $(1-t)q+tp$ satisfies it strictly. There are finitely many rows. Minimality now gives $|q|\le|(1-t)q+tp|$; let $t\uparrow1$. Thus $q=p(u)$, by strict convexity of squared norm. Every subsequential limit agrees, proving continuity even at a lower-dimensional fibre.

At the first rotation translate along a segment from the prescribed translation to $p(u_0)$, follow $p(u)$ along $I$, then translate to the prescribed final translation. Convexity of the endpoint fibres makes these segments safe. This realizes the exact maximum, without assuming the original continuum $A$ was path connected.

If every component of $W$ is convex, a connected body's motion stays in a single component: the union of its occupied positions is the continuous image of the connected product $[0,1]\times K$. Conversely, in any one convex component the convex hull of a feasible body is feasible on the same motion, with no smaller area. Optimize independently in the finitely many components and take the best. Zero-only feasibility is attained by a singleton. For positive approximation apply the grid theorem to each positive component and take the convex hull of its output squares. Clearance is preserved since the erosion of a convex room by a fixed disk is convex. The largest of the resulting areas is a lower bound within the requested tolerance. $\square$

The connected conclusion genuinely needs extra care at point contacts. With equal identity poses in two closed unit squares touching only at a corner, the connected contact optimum is two. Any connected strictly clear body lies in one open square, giving supremum one. For the unrestricted class the two suprema agree, as in the grid theorem.

## 3. An exact family with a curved optimizer

Let $W=c+P$, where $P=-P$ is a convex polygon with interior, and suppose $g_0^{-1}c=g_1^{-1}c=x_*$. All motions are still allowed. Let $I$ be a shorter arc of rotations between the endpoints, using a singleton for equal rotations. Then an optimal body and motion are

$$K_*=x_*+\bigcap_{u\in I}\overline u P,\qquad g_u(x)=c+u(x-x_*)\quad(u\in I), \tag{2}$$

where $\overline u$ denotes the conjugate, i.e. the inverse unit rotation. The formula works for both connected and unrestricted compact bodies.

**Proof.** For any competitor take its convex hull $H$; convexity of $W$ preserves feasibility. The centrally symmetric set $Q=(H-H)/2$ satisfies $uQ\subseteq (W-W)/2=P$ for every visited rotation, regardless of translation. Moreover $\operatorname{area} Q\ge\operatorname{area} H$. Indeed if the vertical range of $H$ is $[a,b]$ and its horizontal slice length at $y$ is $w(y)$, the horizontal slice of $Q$ at $y-(a+b)/2$ has length at least $(w(y)+w(a+b-y))/2$ by subtracting two intervals and halving. Integrate in $y$ (the degenerate case is immediate).

The visited rotations contain an arc between the prescribed endpoints. If this is the shorter arc, $Q\subseteq K_*-x_*$. If it is the other arc, its length is at least $\pi$; since $P=-P$, the arc and its negative cover the circle and $uQ\subseteq P$ holds for all rotations, again giving $Q\subseteq K_*-x_*$. Formula (2) is feasible by construction. $\square$

**Exact description for algebraic inputs.** Give $P$ by unit normals $n_j$ with offsets $b_j>0$. The radial function of $K_*-x_*$ in direction $v\in S^1$ has reciprocal

$$\rho(v)^{-1}=\max_j b_j^{-1}\max_{u\in I} n_j\cdot(uv).$$

Each inner maximum is $1$ if $n_j$ lies on the arc $Iv$ and otherwise is the larger endpoint value. This follows by maximizing the cosine over an arc. Thus the reciprocal is piecewise constant or linear in $v$, with finitely many algebraic break directions: use the arc-endpoint tests and pairwise equalities of the constant and linear pieces on the circle, ignoring identical pieces. Algebraic signs give the cyclic ordering, active pieces and boundary arcs. The reciprocal is positive because $P$ is bounded. The area is $\tfrac12\int\rho^2\,d\theta$ in angular coordinates; constant pieces contribute multiples of arc angles and the others integrate a scaled squared secant by tangent differences. This gives a finite exact expression using algebraic numbers, $\pi$ and inverse trigonometric functions of algebraic arguments, with angle quadrants specified. It is not a claim of algebraic area.

For $P=[-1,1]^2$, center zero, identity to a quarter turn about zero, the rotated normals cover every direction. The intersection is the unit disk and the optimum is $\pi$, with integer room and endpoint data. Even in this convex case, restricting to rational grid bodies can give approximations but not an exact optimizer: every finite union of rational grid cells has rational area.

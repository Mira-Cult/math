# Uniform inner grids for arbitrary polygonal passages

For comparison, [Morris and Behandish](https://arxiv.org/html/2205.05760v3) describe prescribed-motion inverse intersection. The theorem here optimizes over the motion as well as the shape.

A polygonal room can force arbitrarily many changes of contact along a motion. We bound what these changes cost in *area* without bounding their number. The key is to approximate the largest body for each motion, not a possibly fractal body supplied by a competitor.

## Theorem (joint optimization)

Let $W\subset\mathbb R^2$ be any bounded closed polygonal set, given as a finite union of closed triangles, segments and points. Holes, multiple components and touching boundaries are allowed. Prescribe two poses $g_0,g_1:x\mapsto ux+p$ in complex notation, $|u|=1$. All input coordinates are real algebraic. Allow **all nonempty compact bodies**, with holes and disconnected rigid components permitted. Maximize Lebesgue area over bodies $K$ and all continuous paths of poses between the prescribed endpoints with $g(t)K\subseteq W$ at every time, **including contact**.

1. One can decide infeasibility, zero-area-only feasibility and positive-area feasibility separately.
2. In the positive case, for any rational $\varepsilon>0$, one can return a finite union of closed rational grid squares and a continuous motion with positive clearance, and certify
   $$0<L=\operatorname{area}(K)\le \mathrm{OPT}\le L+\varepsilon,$$
   where OPT is the unrestricted contact-allowing supremum. No clearance, vertex bound, rotation schedule, motion modulus or homotopy class is promised on input. The motion uses finitely many algebraically specified pieces.
3. For fixed geometric data, the algorithm below can be implemented in $2^{O(1/\varepsilon)}$ bit operations as $\varepsilon\downarrow0$, times a polynomial in the input length (including the representation of $\varepsilon$). This is not a practicality or optimal-complexity claim.

Consequently allowing every compact body, requiring regular closed bodies, requiring finite polygonal unions, and requiring some positive clearance give the same supremum in the positive case. This does **not** extend by definition to connected bodies, nor assert attainment by a motion at the supremum.

## 1. A uniform boundary price

Take a positive integer $R\ge1$ strictly larger than the norms of all points of $W$ and $g_0^{-1}W$ and the two endpoint translations. Put $B=[-R,R]^2$. Every feasible body lies in $B$; a motion carrying any nonempty body has $|p|\le2R$, by tracking any one body point.

For any compact family $A$ of poses containing $g_0$, put
$$U_A=\bigcap_{g\in A}g^{-1}W,\qquad
d_A(x)=\inf_{g\in A}\operatorname{dist}(gx,W^c)
       =\operatorname{dist}(x,U_A^c).$$
The equality uses the union of complements and rigidity. If $x\in\partial U_A$, then $x\in U_A$ and some pose places it on $\partial W$: the continuous distance has minimum zero on $A$. This is the only compactness in time used for the estimate.

**Exterior cones.** Triangulate the arrangement of the input edges in $[-2R,2R]^2$, including lower-dimensional input pieces in the subdivision. Mark the open triangles outside $W$. Each boundary point of $W$ is in the closure of one such triangle: approach it by exterior points outside the finite edge skeleton. In each marked triangle take its centroid and choose a common rational $0<r\le1$ such that every centroid is at least $2r$ from its triangle boundary. Such an $r$ is effective, e.g. by dyadic halving. The empty-room case is already infeasible.

If $y$ is in the closure of a marked triangle and on $\partial W$, and $c$ is its centroid, then $2r\le|c-y|\le8R$. Set $\alpha=r/(8R)$. Every unit vector within chordal distance $\alpha$ of $(c-y)/|c-y|$ points strictly outside $W$ from $y$ for distances in $(0,r]$: at distance $|c-y|$ it lands within $r$ of $c$, and the open segment lies in the triangle interior. Pull this cone back through a contact pose. At each boundary point of $U_A$ there is therefore such a cone missing $U_A$.

**Finitely many graph patches.** Take $m=\lceil4/\alpha\rceil$ and a direction net consisting of
$$i^\ell \frac{1-t^2+2it}{1+t^2},\quad t=j/m,\quad 0\le j<m,\quad 0\le\ell<4.$$
The parametrization has speed at most two and covers a quarter circle including the next chart's start, so each cone axis is within $\alpha/2$ of a net direction. Cover $B$ by $\lceil4R/r\rceil^2$ boxes of side at most $r/2$. Assign boundary points to their box and one net direction approximating their cone. There are at most
$$P=4m\lceil4R/r\rceil^2$$
groups. In coordinates $(u,v)$ perpendicular and parallel to the assigned direction, two points of a group satisfy $|\Delta v|\le m|\Delta u|$. Indeed, otherwise, ordering by increasing $v$, their unit difference is within $2|\Delta u|/|\Delta v|<\alpha/2$ of the assigned direction, and their distance is less than $r$. The second point would lie in the first point's exterior cone.

For $0<s\le R$, split the $u$ projection of each group into at most $5R/s$ intervals of length at most $s$ (the projection of $B$ has length below $4R$). Each portion fits a rectangle of sides $s,ms$, even if the projected domain has gaps. Enlarging by $5s$ in each direction yields
$$\operatorname{area}\{x:\operatorname{dist}(x,\partial U_A)\le5s\}\le Cs,\qquad
C=55RP(m+10). \tag{1}$$
Finite closed rectangles suffice; measurability of an arbitrary grouping is unnecessary. For empty $U_A$ the layer is empty. In particular every such boundary has area zero, independent of the number of poses, the motion's length or regularity.

## 2. Exact feasibility before approximation

For $Y=W$ and then $Y=\operatorname{int}W$, test whether a connected component $D$ of $Y$ satisfies
$$g_0^{-1}D\cap g_1^{-1}D\ne\varnothing. \tag{2}$$
Use the same finite planar subdivision, keeping relatively open faces of all dimensions contained in $Y$. Join selected faces when one is in the other's closure. The graph components give the components of $Y$: incidence allows a straight segment between relative-interior points, and each component union is relatively closed in $Y$ by finiteness of the complex. The intersections in (2) are finite systems of linear equalities and weak or strict inequalities over the input field, taken in finite disjunction.

Necessity for nonempty feasibility follows by tracking a point; for positive area, $U_A$ has positive area and hence, by (1), an interior point. Its orbit stays in $\operatorname{int}W$. Conversely take an algebraic point $x$ in (2), follow an algebraic polygonal path $q(t)$ in $D$ between its two images, rotate continuously between the prescribed rotations, and translate by $q(t)-u(t)x$. Use normalized chords of unit vectors, inserting a perpendicular intermediate vector if the endpoint rotations are antipodal. This moves the singleton. For the open test the compact polygonal path has positive distance from $W^c$, computable by minimum distances to boundary segments and points. A sufficiently small closed square around $x$ therefore moves with positive clearance. This proves the three-way test; in the zero-only case the singleton attains zero.

## 3. A finite optimization with both certificates

Subdivide $B$ into $N\times N$ closed squares of side $h=2R/N$, choosing the least power of two $N\ge2$ with $Ch\le\varepsilon$. In the positive case, also require $Ch$ smaller than the area of a known feasible square from §2; use a rational positive lower bound for that area. Thus $h\le R$.

On poses use $\Delta(g,g')=|p-p'|+2R|u-u'|$, which bounds displacement of every point of $B$. Use vertices comprising all translations in $[-2R,2R]^2$ on a square grid of pitch $h/16$ paired with the direction net above with parameter $\lceil32R/h\rceil$ in place of $m$, plus the exact endpoint poses. Nearest-grid translation error is at most $h/16$ and the rotation part costs at most $h/8$, a combined error below $h/4$. Join any two vertices at $\Delta\le h$. Interpolate translations linearly and rotations by normalizing their linear interpolation. The rotation chord is at most $1/2$; normalized interpolation follows the short arc, staying within the endpoint chord distance of the start. Thus every intermediate pose is within $\Delta\le h$ of the start vertex.

At vertex $v$ let $S_v$ be the mask of cells whose centers $z$ satisfy $\operatorname{dist}(vz,W^c)\ge3h$. This is an exact test: reject points outside $W$ and compare squared distances to boundary segments and points. Start with $(g_0,S_{g_0})$ and close under
$$(v,M)\longrightarrow(w,M\cap S_w)\quad (v\sim w).$$
At $g_1$ maximize $h^2$ times the number of retained cells; call this value $L$, using zero if none. Equal endpoints allow the zero-edge walk.

**Soundness.** Take the union of all retained closed cells on a maximizing walk. Each point lies within $h$ of a retained center. The center test, cell radius bound and pose interpolation bound leave at least $h$ clearance at every time. Shared edges do not affect area.

**Coverage.** Take *any* feasible motion with image $A$. By uniform continuity there exists a finite subdivision with consecutive poses at $\Delta\le h/2$. Snap these to graph vertices within $h/4$, keeping endpoints exact. This yields a walk. For $x\in U_A$ with $d_A(x)>5h$, its cell center passes every snapped test since the loss from moving to the center and snapping is at most $h+h/4$. Hence any omitted area of $U_A$ lies in the layer in (1). In particular $\operatorname{area}(K)\le L+Ch$ for every competitor. This proof uses the *existence* of a subdivision, never a supplied or computed modulus of an unknown optimal motion. Taking the supremum gives the bound claimed, and the extra mesh condition ensures $L>0$.

An independent verifier can replay the maximizing walk for the lower certificate. For the upper certificate provide any finite list of states containing the initial state, closed under every displayed successor, with every listed terminal mask worth at most $L$. The reachable list itself works. This proves coverage without trusting a heuristic search or just checking sampled times.

## 4. Bit cost and history compression

There are $O((R/h)^3)$ poses, $N^2$ mask bits, and at most $2^{N^2}$ raw masks. A sharper bound follows by applying (1) **again**, this time to each finite visited set $A$ in a walk prefix. Its mask consists exactly of centers with $d_A(z)\ge3h$. In the dyadic quadtree of the mask, a mixed square of side $s\ge h$ has both a passing and a failing center. If the failing center is in $U_A$ it is within $3h$ of the boundary; otherwise the segment between the centers meets the boundary. Thus the whole square lies in the $5s$ layer. At a non-root level ($s\le R$) there are at most $C/s$ mixed squares by disjoint interiors. Summing the geometric progression over non-leaf levels gives at most $1+C/h$ mixed nodes in all, counting the root separately. Encode a mask in preorder using only split, zero and one, splitting only mixed nodes. A full four-way tree with $k$ splits has $4k+1$ nodes. Hence there are at most $2^{O(1+C/h)}$ reachable masks. Ordinary breadth-first search storing explicit bit sets and removing duplicates achieves the claimed bound; even quadratic work in the state count only changes the constant in this exponent.

For clarity about uniformity, one exact input encoding is a common real algebraic number field specified by a dense minimal polynomial, rational isolating interval and rational coordinate vectors in the power basis. With only rational data this is degree one. An arrangement of lines containing all input edges plus enough lines through isolated points and endpoints to refine the input gives polynomially many faces; triangulate each convex cell by a fan. All geometry tests here use fixed-size field formulas on those faces, comparisons, and rational grid indices. Linear feasibility in (2) can use elimination in two variables. Squared distances use dot products and endpoint tests. Sums of two square roots in the pose test can be compared by sign-aware squaring. These operations can be implemented in polynomial bit cost in the data length and grid-index lengths: products reduce modulo the input polynomial, inverses use linear systems in the power basis, and signs use root isolation for the minimal polynomial and the element polynomial (zero tested first). Nonzero quantities from fixed-size formulas have magnitude at least $2^{-\mathrm{poly}(b)}$ for input length $b$, by clearing denominators and bounding the product of the conjugates from below via the resultant. Thus dyadic size and clearance choices take only polynomially many bits. Distances for a polygonal path use a minimum over pairs of segments, not iterated composition of coordinates. Rational input scaling by a common denominator multiplies areas and the requested tolerance by its square and leaves rotations unchanged.

The bit bound is $2^{O(1+C/h)}$ times a polynomial in input length and $R/h$, which specializes to the stated bound for fixed data. If $\varepsilon$ is binary and geometry varies, the crude bound is at most doubly exponential in total input length. There is no polynomial-time claim.

## 5. Where the theorem stops

- For equal endpoint poses, the whole inverse room is optimal. In two disjoint unit squares this gives area two, whereas connected bodies have optimum one. Permitting disconnected bodies matters.
- Zero-only feasibility occurs even for the unit square: take identity and translation by $(1,0)$; the intersection of the endpoint inverse rooms is a segment, and a singleton can cross. Translation by $(2,0)$ instead is infeasible.
- In the positive case requiring *some* strictly positive clearance does not lower the supremum but can destroy attainment. For identical poses in a unit square, area one is achieved with contact, not with strictly positive clearance.

The proof of coverage discards narrow connectors. A corresponding connected-body guarantee for all polygonal passages would need a way to preserve or replace them; it does not follow by selecting the largest retained grid component. Whether a maximizing motion always exists in the unrestricted contact model is separate from the certified approximation theorem.

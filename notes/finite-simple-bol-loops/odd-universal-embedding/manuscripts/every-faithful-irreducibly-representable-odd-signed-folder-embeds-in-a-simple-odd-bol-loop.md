# A signed-top balanced enlargement embeds a faithful odd Bol folder in a simple odd loop

Let $P$ be a nonabelian finite odd group, $\sigma\in\mathrm{Aut}(P)$ with $\sigma^2=1$, $K=I_P(\sigma)=\{a:\sigma(a)=a^{-1}\}$, and $H\le P$. Assume:
1. $K$ generates $P$ and acts sharply transitively on the left cosets $P/H$; $H$ is core-free.
2. $P'\cap Z(P)=1$ and $P$ has a faithful irreducible module $V\ne0$ over an **odd prime field** of characteristic not dividing $|P|$.

Then the genuine loop of $(P,H,K)$ is an actual subloop of a finite simple proper **odd** left Bol loop. Neither $H\le C_P(\sigma)$, freeness of $C_P(\sigma)$ on the origin set, an exact factorization, an automorphic inverse identity, nor simplicity of the input loop is assumed. This is a theorem about the stated faithfully represented input; it does not by itself verify hypothesis 2 for arbitrary loops.

The [earlier coupled transfer](every-finite-odd-bruck-loop-embeds-in-a-finite-simple-proper-odd-bol-loop.md) allowed a general stabilizer in a double but used **every** $y\in Y$ as a row label and the full inverse graph on the abelianized top. Here both are changed: only labels over the original $K$ are allowed and the full old automorphism is retained on the top. This changes generatedness and the middle and final normal cuts.

## 1. The actual cosets and both sharpness proofs

Put $v=|V|$, $A=P'$, $E=P/A$, $W=\{w\in P^V:\prod_x\bar w(x)=1\in E\}$, $Y=W\rtimes(V\rtimes P)$ and $N=W\rtimes V$. The affine group moves sites as usual and its $P$ part acts by conjugating coefficient values. Use the groups
$$
 D=\{(a,b)\in Y^2:\mathrm{top}(b)=\sigma(\mathrm{top}(a))\}
       =(N\times N)\rtimes P,\qquad \tau(a,b)=(b,a).
$$
The pure old $P$ is embedded as $(g,\sigma(g))$. Set $\mathcal H$ to consist of all
$$
       ((w,g),(u,\sigma(g))),\quad w(0)g\in H,\quad u\in V,          \tag{1}
$$
where the first entry has no translation and the second no word. This is a genuine subgroup because $e(w,g)=w(0)g$ is a homomorphism on $W\rtimes P$. Evaluation on $W$ is onto by balancing at a spare site. Thus $|\mathcal H|=|W|v|H|$, and the genuine row set and index are
$$
 I_D(\tau)=\{d_y=(y,y^{-1}):\mathrm{top}(y)\in K\},
 \qquad [D:\mathcal H]=|W|v|K|=v\,|P|^v|K|/|E|.                   \tag{2}
$$

To prove sharpness at **all** points, outside signs $d_y\tau$ form the entire involution class of $\tau$ in $D\rtimes\langle\tau\rangle$ (conjugacy of Sylow subgroups of order two). Its square $I_D(\tau)^2$ is consequently invariant under all of $D$. Likewise $K^2$ is conjugacy-invariant in $P$, closed under inversion and $\sigma$, and $H\cap K^2=1$ by native sharpness in the input. A product of two genuine enlarged marks has coordinates $(a,b)$ with $a$ conjugate in $Y$ to $b^{-1}$, and its first top $g$ is a product of two original marks, so $g\in K^2$. Suppose $(a,b)$ belongs to (1). Realize $Y$ on $V\times P$ by sending $(x,c)$ to $(x',w(x')h c)$ for $(w,u,h)$ and $x'=u+hx$. At the site $0$ fixed by $a$ the fiber multiplier is $e(a)\in H$. Conjugacy to $b^{-1}$ carries this fixed site to one for the pure affine $b^{-1}$, and its multiplier there is $\sigma(g)^{-1}$. Therefore $e(a)$ is conjugate in $P$ to $\sigma(g)^{-1}$, an element of the **same true** $K^2$. The input test forces $e(a)=g=1$. Now $b$ is a pure translation with a fixed site, hence trivial, as is its conjugate inverse $a$. Invariance of the entire enlarged square gives avoidance at every conjugate of (1). By (2), these marks act sharply, and their sandwich closure gives a left Bol loop.

Here is a direct native lookup, also showing what the source loop still controls. For $(a,b)\in D$ with tops $(g,\sigma(g))$ let $u=\beta^{-1}(0)$ for the site permutation $\beta$ of $b$, let $s$ be the fiber multiplier of $b$ at $u$, and let $d$ be that of $a$ at $0$. The unique enlarged mark representing this coset has top the **unique original row $k\in K$ taking $\sigma(g)s^{-1}H$ to $dH$**. Indeed to have $d_y^{-1}(a,b)\in\mathcal H$, the second entry $yb$ must be pure affine $c$ with top $k\sigma(g)$. Its translation is uniquely prescribed by $c(u)=a(0)$ on sites. Setting $y=cb^{-1}$, the first entry fixes site zero and its multiplier there is $s(k\sigma(g))^{-1}d$, in $H$ precisely by this original row condition. No row from an arbitrary top is accidentally reintroduced. Finally the pure old $P$ has stabilizer preimage exactly $H$ in (1), and each $k$ maps to $d_k$. Thus its native cosets really embed with their original products and both divisions.

## 2. The displayed group is the faithful generated left group

The group-only word calculations have short direct proofs. $W'=A^V$ by the two different spare sites for a localized commutator, and $M=W/A^V$ is the balanced augmentation in $E^V$. Translation averaging gives $[M,V]=M$ because $v$ is invertible on $E$. Thus $N'=W$. Also $C_W(N)=1$: commuting with $V$ forces a constant, commuting with $W$ a central value in $P$, and balance puts that value in $A$ since $(v,|E|)=1$. No nontrivial affine site permutation centralizes $W$, which has nonidentity single-site $A$ elements at every site.

Pure rows above the identity top include all $d_n$ for $n\in N$. Their products $d_xd_yd_{xy}^{-1}$ and their swaps yield $(N')^2=W^2$, and on $V^2$ they supply the negative diagonal. The pure old rows generate the graph of $P$. Conjugating the negative diagonal by $g$ and subtracting another of its vectors isolates one wing's differences $(g-\sigma(g))z$, $z\in V$. Some such difference is nonzero by faithfulness: $\sigma$ is not identity since the odd nontrivial $P$ is generated by its inverted set. Its group span is all that wing by irreducibility, and then the other wing also occurs. This proves that the true rows generate $D$, even when the two wing modules are *equivalent*.

A normal subgroup of $D$ in (1) has $Y$-normal second projection contained in the pure affine group, hence disjoint from $W$ and centralizing $W$. The preceding moving-site argument forces that projection to vanish. Its first projection is then $Y$-normal inside $e^{-1}H$. Its intersection with $W$ has $P$-normal evaluation contained in $H$, thus trivial by core-freeness; translation to every site makes that intersection zero. Again centralizing $W$ leaves nothing in the pure affine component and the zero intersection finishes. Thus the action is faithful.

## 3. All normal cuts, with a genuine correlated middle allowed

It suffices in this finite odd complete-inverted, generated and faithful action to prove $|C_L(\tau)|>|L\cap\mathcal H|$ for every nontrivial proper signed normal $L\triangleleft D$. For the precise reason, the [actual maximal-simple-quotient argument](every-finite-odd-bruck-loop-embeds-in-a-finite-simple-proper-odd-bol-loop.md#2-generated-group-faithfulness-and-every-normal-cut) sends any nontrivial proper maximal loop congruence to such a signed kernel with **equality**: the simple factor has an inversion sign, its stabilizer preimage is $\mathcal H L$ after correcting by an original kernel row, and the odd full-inverted and fixed-lifting counts give equality. In particular no assertion that arbitrary group blocks are loop congruences is used.

If $L\le W^2$, let $U=\mathrm{pr}_1 L=\mathrm{pr}_2 L$ and $B=\{b:(b,1)\in L\}$, both $Y$-normal. If $B=1$, commuting with $N\times1\le D$ would give $U\le C_W(N)=1$. Thus $B\ne1$. Its diagonal is fixed; on the other hand $L\cap\mathcal H$ consists only of $(b,1)$ with $b\in B$, $b(0)\in H$. This is a **proper** subgroup of $B$, because the full evaluation of $B$ is normal in $P$ and its translated evaluations together detect $B$. This covers arbitrary correlated lower cuts. Solvability below is by the odd-order theorem of Feit and Thompson.

Otherwise let $J$ be the nontrivial image of $L$ in $V^2\rtimes P$. Then $J\cap V^2\ne1$, since faithfulness on the first wing gives $C_{V^2\rtimes P}(V^2)=V^2$. Both projections of this intersection are all of $V$ by irreducibility and swap, but it can genuinely be a graph, **not** all of $V^2$. Commutate appropriate original lifts in $L$ with independent pure words on each wing. Word parts are invisible on $M$, and the *projection* supplies all translations on the tested wing even when the other translation is forced. Thus $L\cap W^2$ surjects onto $M^2$ by $[M,V]=M$. This is the full abelianization of $W^2$, so the quotient by this normal subgroup is solvable and perfect, hence trivial. Consequently $L$ contains $W^2$ and is the full preimage of $J$.

Now $\bar{\mathcal H}$ in $V^2\rtimes P$ consists of the entire second translation wing and every top. Every member there has exactly $|W|/|K|$ true stabilizer lifts by (1) and $\mathcal H\cap W^2$. The fixed subgroup of $L$ has $|W||C_J(\tau)|$ elements, by actual diagonal lifts. The cut ratio is
$$
                        |K|\,|C_J(\tau)|/|J\cap\bar{\mathcal H}|.
$$
If $J\le V^2$, its fixed subgroup contains the diagonal of each pure second translation belonging to $J$. The ratio is at least $|K|>1$ even for correlated $J$. If the signed normal top image $I\triangleleft P$ is nontrivial, $[V,I]=V$ on each wing: $I$ is nontrivial in a faithful irreducible representation. Now commuting with **independent true translations** shows that $V^2\le J$, so $J$ is the full preimage of $I$. The ratio becomes
$$
                    \frac{|K|\,v\,|C_I(\sigma)|}{v\,|I|}
                       =\frac{|I_P(\sigma)|}{|I_I(\sigma)|}.
$$
It is $>1$ for proper $I$, since $K$ generates $P$. Full $I$ gives $L=D$, not a proper cut. This exhausts the possibilities and proves simplicity. A nonzero pure second translation lies in $\mathcal H$, so faithfulness excludes associativity, and [odd Moufang solvability](https://arxiv.org/pdf/math/0208231) excludes Moufangness. No exact-factorization embedding criterion was used.

[Author checker](../code/verify_genuine_signed_top_simple_enlargement.py) · [stdout (research source)](https://github.com/Mira-Cult/math-wip/blob/e677140723d5087798d06014df1e0ccb2df26a1e/problems/0323-finite-simple-non-moufang-bol-loops/evidence/genuine-signed-top-simple-enlargement.out). A native non-Bruck 15-point input gives its own signed group of order 75 and a faithful irreducible $\mathbb F_{11}^3$ action. All $225$ original products are recovered via the enlarged chart, plus $580$ actual host Bol triples and $580$ raw nonidentity-origin transports. There are real middle graph cuts with both full projections but no nontrivial pure axis; their true cut ratios are $1815$ and $165$. These computations do not enumerate the enormous simple loop. New transfer author verified, not independently audited at freeze.

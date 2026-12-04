# Every finite odd Bruck loop is a subloop of a finite simple proper odd left Bol loop

**Theorem.** Every finite left Bruck loop of odd order, with its own multiplication, is isomorphic to a subloop of a finite simple non-Moufang left Bol loop of odd order. A finite list of such loops can be accommodated simultaneously. The hosts constructed here **do not even embed in any finite exact-factorization Bol loop**. They are not asserted to be G-loops. This is not an embedding theorem for all odd Bol loops.

The distinction matters: in a Bol loop from an exact factorization of groups a pair satisfies the automorphic inverse identity only if its two labels commute in the factorized group, so [every Bruck subloop of such a loop is an abelian group (research source)](https://github.com/Mira-Cult/math-wip/blob/e677140723d5087798d06014df1e0ccb2df26a1e/problems/0323-finite-simple-non-moufang-bol-loops/manuscripts/bruck-subloops-of-exact-factorization-loops-are-exactly-abelian-subgroups.md). We change the actual stabilizer, not the definition of subloop. The host and its simplicity proof use the balanced coefficient group of the [previously reviewed transfer, §1 (research source)](https://github.com/Mira-Cult/math-wip/blob/e677140723d5087798d06014df1e0ccb2df26a1e/problems/0323-finite-simple-non-moufang-bol-loops/manuscripts/universal-right-nuclei-simple-odd-bol-loops.md#1-balanced-coefficients-without-a-chief-series-restriction), but its exact-factor stabilizer, its regularity theorem and its normal-cut conclusion do **not** automatically survive. They are reestablished below.

## 1. A coupled simple-host transfer

Let $P$ be a nonabelian finite odd group, $A=P'$, $E=P/A$, with $A\cap Z(P)=1$. Let $P$ act faithfully and irreducibly on a nonzero elementary abelian group $V$ over its odd prime field of characteristic not dividing $|P|$. Write $v=|V|$. Suppose $\Lambda\le P^2$ has order $|P|$ and satisfies:
* if $(s,t)\in\Lambda$ and $s$ is conjugate in $P$ to $t^{-1}$, then $s=t=1$;
* $S=\{s:(s,1)\in\Lambda\}$ is core-free in $P$;
* $T=\mathrm{pr}_2\Lambda$ normally generates $P$.

No product decomposition of $\Lambda$ is required. On the left cosets of $\Lambda$ in $P^2$ the marks $d_p=(p,p^{-1})$ are sharply transitive: the two components of a difference of distinct marks are conjugate inverses, the avoidance assumption is invariant under independent conjugations, and the index is $|P|$. They contain the identity and are closed under inversion and sandwiches. They therefore define a left Bol loop, denoted $B(P,\Lambda)$. This follows directly from $L_xL_yL_x=L_{x(yx)}$; the action need not be faithful.

**Transfer.** $B(P,\Lambda)$ embeds in a finite simple proper odd Bol loop of degree
$$
                           v\,|A|\,|P|^v .                              \tag{1}
$$
Let $W=\{w\in P^V:\prod_x\overline{w(x)}=1\in E\}$, $\Gamma=V\rtimes P$, $Y=W\rtimes\Gamma$. The top $(v_0,h)$ moves sites by $x\mapsto v_0+h x$ and conjugates coefficient values by $h$. We distinguish the subgroup $W\rtimes P$ fixing the site zero, and the pure affine subgroup $\Gamma$ of $Y$ with no coefficient word. On them use **different maps**, respectively
$$
        e(w,h)=w(0)h,\qquad j(v_0,k)=k .
$$
Both are genuine epimorphisms (the first also maps the word subgroup onto $P$ by balancing at another site). In $Y^2$ form
$$
        \mathcal H=\{(x,y)\in(W\rtimes P)\times\Gamma:
                                      (e(x),j(y))\in\Lambda\}.         \tag{2}
$$
The kernels of these two epimorphisms have orders $|W|,v$. Thus $|\mathcal H|=|Y|$ and $\mathcal H\cap P^2=\Lambda$ on the pure copy. Our loop is on $Y^2/\mathcal H$ with the actual marks $d_y$, $y\in Y$.

**All conjugate stabilizers.** Realize $Y$ on the fibers $V\times P$ by
$$
 (w,v_0,h)(u,b)=(u',\,w(u')h b),\qquad u'=v_0+h u .
$$
The semidirect multiplication verifies the formula. At a fixed site of a permutation in this action its fiber map is left multiplication by one element of $P$. Under conjugation in $Y$ the base site moves and the multiplier is conjugated in $P$. If $(x,y)\in\mathcal H$ and $x$ is conjugate in $Y$ to $y^{-1}$, use the fixed site $0$ of $x$. Its fiber multiplier is $e(x)$. At the corresponding fixed site of $y^{-1}$ the multiplier is $j(y)^{-1}$ because $y$ is pure affine. Consequently $e(x)=j(y)=1$ by the hypothesis on $\Lambda$. Now $y$ is a pure translation with a fixed site, so $y=1$ and $x=1$. This excludes all nontrivial differences of two genuine marks from every conjugate of $\mathcal H$. Its index is precisely the mark count, so the resulting **actual** loop is sharp, not merely a putative quotient tableau. Left Bol follows as before. The pure inclusion takes native marked cosets of $P^2/\Lambda$ injectively to native marked cosets of $Y^2/\mathcal H$, since the actual subgroup preimage is $\Lambda$ and every source mark goes to the mark with the same index. It preserves products and both divisions.

## 2. Generated group, faithfulness and every normal cut

Here are the group facts independent of the old stabilizer. The commutator group of $W$ is $A^V$: isolate a commutator of any two values at one site by balancing the two words at **different** spare sites. In $M=W/A^V=\ker(E^V\to E)$ the translation average has zero image, since a balanced constant is zero and $v$ is a unit on $E$. Hence $[M,V]=M$. Since $[V,P]=V$ by faithful irreducibility, one has $Y'=W\rtimes(V\rtimes A)$ and $Y/Y'=E$. A word centralizing $Y'$ must be constant by translations, central in $P$ by full evaluations, and valued in $A$ by balance; therefore $C_W(Y')=1$. Also an element centralizing $W$ cannot move a site, by testing a single-site nonidentity $A$-word, so its affine component is trivial. All these claims hold for the actual coefficient group, including when $A$ and $E$ share primes.

The group generated by the marks in $Y^2$ is
$$
        D=\{(y_1,y_2):\bar y_1\bar y_2=1\text{ in }E\}.
$$
Indeed $d_a d_b d_{ab}^{-1}=(1,a^{-1}b^{-1}ab)$ and swapping supplies the other copy of $Y'$, while the marks supply the inverse graph on $E$. Its sign $\tau$ swaps the two factors, and the marks are its entire inverted subset. Its true stabilizer is $H=D\cap\mathcal H$. The group $D$ acts **faithfully**: an action kernel inside $H$ has $Y$-normal second projection contained in the pure $\Gamma$ by subdirectness. Such a projection is trivial, since it meets $W$ trivially and must centralize $W$. Its first projection is then $Y$-normal inside $e^{-1}S$. Its intersection with $W$ has evaluation at $0$ normal in $P$ (conjugate by every constant top) and contained in $S$, hence trivial. Translations give this at every site, so the first projection likewise has zero intersection with $W$ and must centralize $W$. It is then trivial by the same moving-site argument. Thus $D$ is the genuine left multiplication group. The index $[D:H]=[Y^2:\mathcal H]=|Y|$ by already proved sharpness, giving (1).

We apply the [signed-cut criterion, exact source 65a3e58d (research source)](https://github.com/Mira-Cult/math-wip/blob/e677140723d5087798d06014df1e0ccb2df26a1e/problems/0323-finite-simple-non-moufang-bol-loops/manuscripts/odd-folder-radicals.md#candidate-simplicity-criterion-using-τ-stable-normal-subgroups) only now: for a finite odd faithful, generated, sharply transitive complete-inverted folder it suffices that $|C_L(\tau)|>|H\cap L|$ for every proper nonidentity $\tau$-stable normal $L\triangleleft D$. For precision, if the loop had a nontrivial maximal proper normal subloop, take its actual quotient loop $Q_0$ and $\rho:D\to\mathrm{LMlt}(Q_0)$. The kernel $L$ is nonidentity (it contains a nonidentity row from that subloop) and proper. A nonassociative simple $Q_0$ has trivial twisted radical by [FKP, Cor. 5.11 and Prop. 3.9](https://arxiv.org/pdf/math/0208231), and hence a sign inverting its rows; an associative simple odd $Q_0$ is cyclic of prime order and also has a sign. On the generators these intertwine $\rho$ and $\tau$, so this particular $L$ is signed. The preimage of the new origin stabilizer is $HL$: correct any $g$ moving the origin into the kernel subloop by the inverse of the actual kernel row reaching that point. Thus $|Q_0|=[D:HL]$. In an odd group the full inverted set consists of $z\tau(z)^{-1}$ (use the square root of any inverted element) and its size is the index of the fixed group. The image of our full set is therefore the full inverted set downstairs; it consists of the sharp $|Q_0|$ quotient rows. Fixed cosets lift through the odd $L$. Comparing these two counts in $D/L$, and using $|C_D(\tau)|=|H|$ from sharpness in $D$, gives $|C_L(\tau)|=|H\cap L|$, precisely the excluded flat cut. No converse assumption on arbitrary orbit partitions or arbitrary congruence kernels is involved.

*Inside $W^2$.* For such $L$ let $U=\mathrm{pr}_1 L=\mathrm{pr}_2 L$, $B=\{x:(x,1)\in L\}$. Both are $Y$-normal, $B^2\le L$, and $B\ne1$: with $B=1$ the commutators with $Y'\times1\le D$ would imply $U\le C_W(Y')=1$. The diagonal of $B$ is fixed, whereas (2) gives
$$
                |H\cap L|=|B\cap e^{-1}S|<|B|\le|C_L(\tau)|.
$$
Indeed if all $e(B)$ were in $S$, normality and translated evaluations would force $B=1$. No splitting of the actual subdirect $L$ is used.

*Every other cut contains $(W\rtimes V)^2$.* In $D/W^2\le\Gamma^2$ a nontrivial normal signed image intersects $V^2$ nontrivially by faithfulness and $C_{\Gamma^2}(V^2)=V^2$. Its projections there are both $V$ by irreducibility and swap. Commutating with $A\times1$ isolates $V\times1$, since $A\ne1$ and $[V,A]=V$ by irreducibility, and swap gives the other copy. In $L$ lift each pure translation separately. Commutating with the appropriate copy of $W$ gives all of $(W/A^V)^2$ in the image of $L\cap W^2$, since $[M,V]=M$ and word conjugations act trivially on $M$. This is the full abelianization of $W^2$. The quotient by this **normal** subgroup is solvable by the Feit–Thompson odd-order theorem and is perfect, hence trivial. Thus $W^2\le L$ and $L$ contains the full indicated inverse image of $V^2$, without choosing normal complements.

*The remaining correlated tops.* Write $I$ for the image in $\widehat P=\{(h_1,h_2):\bar h_1\bar h_2=1\}$. Then $L$ is its full inverse image. Its fixed subgroup has order $|W|v |C_I(\tau)|$ by actual diagonal lifts. Above $(h_1,h_2)\in I$ there are no members of $H$ unless $h_2\in T$. Otherwise there are $v$ second translations, and $|W||S|/|P|=|W|/|T|$ choices of first word, because $w(0)h_1$ must belong to the **single fiber** of $\Lambda$ over $h_2$. In particular the count is not a claim that the two factor memberships are independent. Put $U=\mathrm{pr}_1 I=\mathrm{pr}_2 I$ and $B=\{x:(x,1)\in I\}$. Both are $P$-normal, $B\le A$, and $I/B^2$ is the graph of an involutory automorphism $\alpha$ of $U/B$ by swap (including the identity automorphism). The true ratio is therefore
$$
             \frac{|C_L(\tau)|}{|H\cap L|}
                     =[T:T\cap U]\,|\mathrm{Fix}(\alpha)|.
$$
Here $|I\cap(P\times T)|=|B||T\cap U|$ and $|C_I(\tau)|=|B||\mathrm{Fix}(\alpha)|$. Equality forces $T\le U$ and hence $U=P$ by normal generation. A fixed-point-free involutory automorphism inverts the entire group: $x\mapsto x^{-1}\alpha(x)$ is injective, hence surjective, with all its values inverted. Thus $P/B$ is abelian, $B=A$, and $I$ is the entire inverse graph $\widehat P$. This is not a proper cut. All proper signed cuts are strict, proving simplicity. A nonidentity pure second translation is in $H$, so the faithful loop is not a group. A finite simple nonassociative odd left Bol loop cannot be Moufang by [FKP, Proposition 6.11](https://arxiv.org/pdf/math/0208231). No simple exact host or embedding criterion was used to establish the parity, order or simplicity here.

## 3. Diagonal input, actual Bruck multiplication, and the sharp separation

For $\Lambda=\Delta P$ the inverse-conjugacy assumption always holds: no nonidentity element of a finite odd group is conjugate to its inverse, as such conjugation would act on its cyclic subgroup by an automorphism of order two. The other hypotheses are $S=1$, $T=P$. On the native mark labels the group diagonal coset loop is
$$
                        x\circ y=(xy^2x)^{1/2}.                        \tag{3}
$$
Indeed the coset of $(a,b)$ is determined by $ab^{-1}$; the mark $d_z$ maps to $z^2$, and the product $d_xd_y$ maps to $xy^2x$. These are group roots in an odd group, hence unique and preserved by group embeddings.

There is also a constructive inverse for the *full host* coset chart. Write an element of $Y$ as a site permutation and its input-indexed fiber multipliers. Given a pair $(a,b)\in Y^2$, let $\beta$ be the site action of $b$, $u=\beta^{-1}(0)$, $s$ its multiplier there, and $d$ the multiplier of $a$ at $0$. For $d_z^{-1}(a,b)\in\mathcal H$, the second component $zb$ must be pure affine with some linear top $k$. The first must fix site zero, and its multiplier there must be $k$. These requirements read $s k^{-1}d=k$, uniquely solved by
$$
                           k=s(s^{-1}d)^{1/2}.
$$
Choose the unique translation of that pure affine element $c$ taking $u$ to the site $a(0)$ and put $z=cb^{-1}$. Both components now satisfy (2). Here $a(0)$ means the site component, not its fiber multiplier. This inverse allows literal native multiplication by applying it to $d_xd_y$.

For any finite odd Bruck loop $L$, its group $R=\mathrm{LMlt}(L)$ is odd by [FKP, Theorem 6.7](https://arxiv.org/pdf/math/0208231). Its native row map injects into $(R,\circ)$ with product (3): by the left Bol identity and left powers,
$$
 L_x L_y^2 L_x=L_{x(y^2x)}=L_{(xy)^2}=L_{xy}^2.
$$
The middle step is the **Bruck** identity recorded in [FKP, Remark 6.16](https://arxiv.org/pdf/math/0208231), not a statement that an arbitrary Bol loop equals its Bruck associate.

For completeness any finite odd $R$ embeds in some suitable auxiliary $P$. Enlarge trivial $R$ to $C_3$ if necessary. Choose an odd prime $p\nmid|R|$ and put $N=\{a\in\mathbb F_p^R:\sum a_x=0\}$, $P=N\rtimes R$ with regular movement of sites. Only the zero constant is balanced, and $R$ acts faithfully on $N$: a site permutation fixing every coordinate difference must fix every site. Thus $Z(P)=1$ and $P$ is nonabelian. Choose an odd prime $\ell\nmid |P|$ with $\ell\equiv1\bmod p$ (a divisor of $\Phi_p(M)$ for $M$ divisible by $2p|P|$ works). Over $\mathbb F_\ell$ take a vector at each site of $R$, with $a$ acting by the scalars $\xi^{a_x}$ for an order-$p$ scalar $\xi$ and $R$ shifting sites. The distinct coordinate characters on $N$ span the dual (and separate the sites); the character projections exist over this actual prime field by coprime averaging. Transitivity now makes the representation irreducible, and the diagonal plus permutation actions make it faithful. This provides the required $V$. The true marks of $R$ embed in those of $P$ by (3), and thence in the simple host by §1. For simultaneous embedding use the direct product of the given finite odd Bruck loops.

The hosts in this diagonal construction **cannot embed in any finite exact-factorization Bol loop**, whether or not one invokes the preceding obstruction about Bruck subloops. Indeed for each $1\ne p\in P'$ the pure $(p,p)$ belongs to $H$ and is fixed under $\tau$ in the actual faithful $D$. Write it as a word in the genuine rows. The word with every input row inverted gives the **same** element by the swap, and both fix the origin. In any exact-factorization host $Z=S_1T_1$ the two words of ambient representative pairs are $(a,b)$ and $(b,a)$. If both fix the same point, $a,b$ each belong to both of two opposite conjugate factors. Those intersections are trivial by exactness, so both words act trivially everywhere, contrary to faithfulness on the embedded source. In fact the native based automorphisms inside the true left group of (2) are exactly the diagonal of
$$
                   \{p\in P':(p,p)\in\Lambda\},                      \tag{4}
$$
by the [centerless native row-normalizer criterion (research source)](https://github.com/Mira-Cult/math-wip/blob/e677140723d5087798d06014df1e0ccb2df26a1e/problems/0323-finite-simple-non-moufang-bol-loops/manuscripts/the-midpoint-action-recognizes-odd-bol-subloops-of-exact-hosts.md#2-identity-rebasing-and-an-intrinsic-automorphism-obstruction). The fixed subgroup of $D$ is the diagonal of $Y'$ by oddness; its elements in (2) must be pure $P$, giving (4). It is all of $P'$ in the diagonal case. Only (4), not the embedding theorem, uses that normalizer criterion.

**Explicit finite witness.** Let $P=C_{31}\rtimes C_3$ act on $V=\mathbb F_{125}^+$ by order-31 scalars and $5$-Frobenius. This action is faithful and prime-field irreducible since $\mathrm{ord}_{31}(5)=3$, and $P'=C_{31}$ misses $Z(P)=1$. The host degree is exactly $125\cdot31\cdot93^{125}$; it contains the genuinely nonassociative $93$-point Bruck loop (3). Its nonidentity diagonal $C_{31}$ inside the true left group fixes the original identity; a generator moves $62$ of those $93$ native points by conjugation.

[Author checker](../code/verify_coupled_diagonal_simple_bruck_host.py) · [stdout (research source)](https://github.com/Mira-Cult/math-wip/blob/e677140723d5087798d06014df1e0ccb2df26a1e/problems/0323-finite-simple-non-moufang-bol-loops/evidence/coupled-diagonal-simple-bruck-host.out). It computes every one of the $8,649$ source products as native products of the full balanced-group host, all $804,357$ source Bol triples, $1,800$ actual full-host Bol triples and raw-coset charts, and all upper signed-normal cuts for the order-93 prime-field example (true ratios $93,3,1$, equality only for the entire group). It also verifies all $225$ native products of a separate nonassociative Bruck loop of order $15$ in its own odd left group and demonstrates failure of an inverse-coupling substitute. It does not enumerate the full simple host. New coupled proof and checks are author verified; no independent acceptance of this revision, historical priority or full finite simple Bol classification is asserted.

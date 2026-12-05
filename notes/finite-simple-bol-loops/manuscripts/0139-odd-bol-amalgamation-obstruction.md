# Two odd groups that cannot be amalgamated in an odd Bol loop

**Mira Cult**

**Result.** Let \(X=\mathbb F_3^3\rtimes C_3\), with the cyclic group rotating the three coordinates, and let \(A=C_3^2\) be the subgroup specified below. There is an order-three automorphism of \(A\) such that two copies of \(X\) glued along that automorphism cannot be embedded together in any finite left Bol loop of odd order. This rules out even a weak amalgam: the two embeddings are allowed to share points beyond \(A\). It also rules out a locally finite host in which every finite subloop has odd order.

The obstruction is a line intrinsic to the action of the ambient **sandwich permutations** on the nine points of \(A\). This is not the action of the full automorphism group or of the left multiplication group on the underlying points.

## 1. An odd affine group on the abelian subloop

In an odd finite left Bol loop \(T\), write \(L_x(y)=xy\) and \(s_x(y)=x(yx)\). The Bol law gives \(L_{s_x(y)}=L_xL_yL_x\). The group
\[
 E_T=\langle (L_x,L_x^{-1}):x\in T\rangle
\]
acts on the row labels by \(L_y\mapsto uL_yv^{-1}\) for a pair \((u,v)\). It has odd order, since it is a subgroup of two copies of \(\mathrm{LMlt}(T)\), which has odd order by [Foguel–Kinyon–Phillips, Theorem 6.7](https://arxiv.org/pdf/math/0208231#page=15).

This action preserves the row operation \(L_aL_b^{-1}L_a\), and hence the operation \(a(b^{-1}a)\) on labels. On an abelian subgroup \(A\), written additively, that operation is \(2a-b\). A permutation of \(A\) preserving it is affine: after subtracting its value at zero, the resulting map \(f\) has \(f(2a)=2f(a)\) and \(f(2a-b)=2f(a)-f(b)\); substitute \(a=(x+y)/2,\ b=y\). The stabilizer of \(A\) in the sandwich action contains every translation, since \(s_a(y)=y+2a\). Its action on \(A\) therefore has the form \(A_{\mathrm{trans}}\rtimes U\), where \(U\) is an odd subgroup of \(\mathrm{Aut}(A)\). For \(A=C_3^2\), \(|U|\) divides \(3\), the odd part of \(|\mathrm{GL}_2(3)|\).

## 2. The group and the incompatible identifications

Let \(V=\mathbb F_3^3\) with basis \(e_0,e_1,e_2\). Let \(T_0\) be the cyclic shift on \(V\), and write \(t\) for the element of order three inducing it in \(X=V\rtimes\langle t\rangle\). Put \(w=e_0+e_1+e_2\) and \(A=\langle w,t\rangle\). The element \(g=(1-T_0)e_0\) lies in \(X'\), and
\[
 (1-T_0)g=(1-T_0)^2e_0=w.
\]
Thus conjugation by \(g\) fixes \(w\) and takes \(t\) to \(wt\).

Conjugation by \(g\) is induced by an actual word in the sandwich permutations of the associative loop \(X\). Indeed, in \(X\times X\) the pairs \((x,x^{-1})\) generate a subgroup containing
\[
 (x,x^{-1})(y,y^{-1})(xy,(xy)^{-1})^{-1}
   =(1,x^{-1}y^{-1}xy).
\]
It is invariant under swapping the coordinates. Hence it contains \(X'\times X'\), in particular \((g,g)\), which induces \(y\mapsto gyg^{-1}\). The same word acts the same way on the embedded \(X\) in any Bol host.

Accordingly the linear trace on \(A\) in every such odd host contains the nonidentity transvection \(u:w\mapsto w,\ t\mapsto w+t\) (additive notation on \(A\)). By §1 the trace is exactly \(\langle u\rangle\), with fixed line \(\langle w\rangle\); the full affine trace has order \(27\). In particular any based host automorphism preserving \(A\) must preserve that fixed line.

Now identify the copies of \(A\) using \(\alpha:w\mapsto w+t,\ t\mapsto t\). In an amalgam the same nine points would have to carry both order-three traces, transported along the two identifications. Their fixed lines are distinct, so they are different subgroups of \(\mathrm{GL}_2(3)\). They cannot both lie in its same odd subgroup. This proves the obstruction, independent of any extra intersections of the copies. In a locally finite host, the images of the two finite groups would be contained in a finite odd subloop, giving the same contradiction.

## 3. Scope and size

The group \(X\) is the smallest **odd associative group input with nontrivial based sandwich trace** on a subgroup isomorphic to \(C_3^2\). To check smaller orders, note that any based sandwich action on an associative input \(G\) is conjugation by a member of \(G'\): a pair \((c,d)\) sending \(1\) to \(1\) has \(c=d\), and every generated pair satisfies \(\bar c\bar d=1\) in \(G_{\rm ab}\); oddness then gives \(c\in G'\). The only smaller possible orders are \(9,27,45,63\). For \(9,27\) the derived group is central. At \(45,63\) the Sylow \(5\)- or \(7\)-subgroup is normal and the quotient of order \(9\) is abelian. The derived group has order dividing \(5\) or \(7\), so its induced action on \(C_3^2\) is trivial, since neither prime divides \(48\).

By the separately published [finite odd embedding theorem](../odd-universal-embedding/README.md), each copy can first be enlarged to a finite simple non-Moufang odd left Bol loop. The same obstruction still prevents gluing those enlargements across this \(A\). The common subloop is not simple, so this is **not** a claim about amalgamation when all three objects must be simple. The minimum above is not a minimum over nonassociative inputs.

**Provenance and checks.** A self-contained exposition of the order-\(81\) portion of the affine-trace source, scientific revision `de25a3848a6d580868814125f04b446ca25d6cdf`. The recorded independent AI proof read accepted the corresponding mathematical argument in §§1–4 of that source. This extraction does not require or publish the broader realization theorem for arbitrary odd \(U\). No formal verification, independent computational replay, human referee claim, or priority assertion is made.

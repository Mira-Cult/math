# One bounded countable table activates every relative limit-computable gap in a principal

The relative two-input test of [Reverse jump comparison, §1](reverse-jump-comparison.md) can be run simultaneously at every proper pair in one actual principal, not only at a fixed finite list. The roof paid for the activations is separate from the input principal. No uniform degree-theoretic choice of a *good* pair is needed.

Write $`X=\bigvee\bar a`$ for the genuine finite join of the free input tuple. Suppose $`R(\bar a)`$ is an ordinary arithmetic predicate of representative tapes invariant under replacing the tapes by Turing-equivalent ones. Assume that whenever $`R`$ holds and $`X`$ is array recursive, there are actual degrees

```math
b<y\le X,\qquad y\le b'.                  \tag{1}
```

Then $`R`$ has a pure parameter-free $`\Pi_3`$ definition, effective from its arithmetic syntax under this semantic promise. In particular the unrestricted assumption that $`X`$ bounds at least one positive degree below $`0'`$ at all true inputs suffices; no bound on $`X`$, no naming of such a degree, and no finiteness of the set of eligible lower degrees is required. The same conclusion holds when the zero joint is allowed as another exception, by the closed numerical check below.

## 1. The activation and the two distinct roofs

For $`b<y`$ put

```math
P(b,y,m,d):\quad b\le m<d,\quad d=m\vee y,\quad C(m,d),\quad N(m,d).
```

Here $`C`$ is minimal complementation on $`[m,d]`$, and $`N`$ is the actual ambient clause

```math
\forall u,z,H\ \exists v,w\
 \bigl[\neg(m\le u\land u\le z\land d\le z\land z<H)
       \ \lor\ m<v<u\ \lor\ (u\le w<H\land w\nleq z)\bigr].
```

We use two facts of the relative test:

* At every $`b<y`$ there is such a pair $`m,d`$, with $`d=m'`$. This is the two-bit joining argument over $`b`$, with the actual jump satisfying $`C,N`$.
* At every $`b<y\le b'`$ **any** such pair has $`d`$ absolutely array nonrecursive (ANR). Indeed $`d=m\vee y\le m'`$; this is the only bound used in [the bounded complementation gate, §3](../proof.md). Its two cases over $`m`$, including the minimal-auxiliary theorem for the non-DNC case, apply unchanged.

A single degree $`B\ge X`$ may be chosen to bound *all* the witnesses for all pairs $`b<y\le X`$. There are countably many such pairs, since all lowers of any fixed oracle are represented by its total binary computations. Choose witnesses separately, then take an ordinary countable direct sum of representatives and $`X`$. This proves existence, not an effective uniform choice. We do **not** demand activations on all pairs below $`B`$; raising the roof must not enlarge the set of obligations.

## 2. A common leading packet

Let $`L(X,B)`$ mean $`X\le B`$ and

```math
\forall b<y\le X\quad
                       \exists m,d\le B\ P(b,y,m,d).                \tag{2}
```

This particular semantic assertion admits a pure $`\Sigma_3`$ formula. Use the [whole-cut projection and signed-table interface, §§1–2](whole-ideal-coding.md) with both cut parameters equal to $`B`$. Its actual cut is exactly $`[0,B]`$. Hold a key for the actual $`X`$ and verify the projection at that leading handle. No jump-ideal or reflection condition on $`[0,B]`$ is imposed.

In addition to signed order use one arbitrary signed numerical four-place relation $`F`$ on row keys. Require all of the following by the finite signed-subformula check on the numerical rail:

1. For every pair of keys representing $`b<y\le X`$, there are keys for $`m,d`$ with $`F(b,y,m,d)`$ true.
2. Every positive $`F`$-entry satisfies $`b<y\le X,\ b\le m<d,\ d=m\vee y`$ and $`C(m,d)`$. The join is just the internal least-upper-bound formula. For $`C`$ check that each $`m<c<d`$ has an $`m<u<d`$ with no $`m<t<u`$ and with $`d`$ below every common upper bound of $`c,u`$ in the principal. Both joins are actual joins, since the genuine ambient joins are below their exhibited bounds and thus in the principal. Every intervening point is present too. All these checks involve only quantification over numerical keys, comparison by the signed order and applications of $`F`$. We may require invariance of $`F`$ under signed order aliases, though no uniqueness of outputs is needed.

Finally impose $`N(m,d)`$ *ambiently* for every positive $`F`$-entry. This does not put fresh degree handles after a universal test. Open universally all four keys and their positive table application, together with proposed lift and projection handles for the last two keys and the arbitrary $`u,z,H`$. A false purported positive application or handle is treated exactly as in the cited interface: a failed quantifier-free address sign invalidates the opening immediately, and the failure of a proposed universal lift or maximal-cut graph has one existential order discrepancy. In particular for a proposed lift $`w_i=h\vee n_i`$ the graph consists of upper-bound signs and universal leastness; for its projection $`a_i`$ the graph is $`a_i\le B,w_i`$ and $`\forall t[(t\le B,w_i)\Rightarrow t\le a_i]`$. Graph errors use the final existential block. On a true opening demand the displayed disjunction of $`N`$ using just $`v,w`$ there. The positive application is opened by its actual typed witnesses, not by the absence of a negative label. Thus the only extra demands on the last block are discrepancies or the two true ambient replies. Nothing asks for certification of a new existentially chosen join after a universal input. All clauses, including the numerical child and coverage clauses, share a single universal–existential tail.

For soundness an actual pair in (2) has true keys by onto coverage. The numerical obligation supplies positive table evidence for some output keys. Their true projections exist, so the universally opened ambient test verifies $`N`$ for those very outputs. This proves (2) literally. For completeness choose actual witnesses to (2), mark their representative tuples in $`F`$ up to aliases, and put the true order, signs and subformula tables on a genuine presentation of the whole principal. All are available as countable relations by the interface; no effective resource is demanded from $`B`$ itself to present that list or table.

## 3. The compiler

Use the [ANR-supported arithmetic-tuple theorem, §2](supported-compiler.md) for the genuine arithmetic relation

```math
R(\bar a)\land \bigl(\bigvee(\bar a,B)\text{ is ANR}\bigr).
```

Write $`S_R(\bar a,B)`$ for its pure $`\Sigma_3`$ negation. The wrong trial is

```math
\exists X,B\ \left[X=\bigvee\bar a\ \land\ L(X,B)
                                      \ \land\ S_R(\bar a,B)\right]. \tag{3}
```

The first equality requires only upper-bound signs and a universal leastness test. The last two clauses are positive uses of pure $`\Sigma_3`$ formulas. Thus the initial handles and disjoint packets merge into one leading existential block, with all testers in the second and all repairs or positive witnesses in the third.

If $`R`$ is false, choose the common actual $`B`$ of §1, and $`S_R`$ holds regardless of its degree. If $`R`$ holds and $`X`$ is ANR, every $`B\ge X`$ is ANR. Otherwise take the actual pair from (1). Its activated top $`d`$ must be ANR by §1, and $`B\ge d`$ is ANR as well. In either true case $`S_R`$ fails. Hence negating (3) gives the claimed definition.

If the support promise allows $`X=0`$ as another exception, include $`X>0`$ in (3) by one strict-lower witness. Add the separate wrong disjunct that all free inputs are zero (a universal order test) and $`R`$ is false on the tuple of computable representatives (a closed numerical sign on the same standard-rail compiler). This is still pure $`\Sigma_3`$. An empty list of free inputs just uses the closed numerical sign.

## Scope

The argument applies, for instance, to a principal containing any genuine c.e.-and-above pair, even without an identified or uniformly selectable such pair. It says nothing by itself about a nonzero AR principal containing **no** pair $`b<y\le b'`$. For example a hyperimmune-free principal has no such pair: every lower remains hyperimmune-free over any smaller base, whereas a proper limit-computable extension computes its own first agreement times with longer and longer prefixes of a base-computable approximation. Indeed for a limit approximation $`A_s\to A`$ over the base take $`f(n)=\min\{s\ge n:A_s\upharpoonright n=A\upharpoonright n\}`$. If a base-computable bound $`h`$ held past a fixed cutoff, then on input $`k`$ one could find $`n>k`$ past the cutoff with bit $`k`$ constant throughout $`[n,h(n)]`$. Such $`n`$ exist by convergence, and that bit is correct by $`f(n)\le h(n)`$, contradicting properness.

## Independent checks

The exact 9,077-byte review draft passed root and Adversary on §2, including the universal opening of positive entries and the absence of a post-tester join, and Race on §§1,3 and scope. These checks import the cited signed-table and ANR-supported compiler results, as well as the relative activation argument.

# Transporting local codes inside a principal interval

This proof excerpt supplies the numbered construction used in the three-block argument. Section numbers are retained so the proof references stay exact.

## 1. SW local codes only need the principal bridge

Write $`K=\mathbf0'`$. Let $`I`$ be the actual intermediate ideal, with $`K\in I`$, and let literal $`Q`$ (degree $`q`$) compute a presentation of $`I`$ by one representative per degree, including its true order. Suppose

```math
\rho:[0,q']\ \cong\ [0,b]
```

is an actual order isomorphism of full ambient lower intervals, with $`I\subseteq [0,q']\cap[0,b]`$, which restricts to an actual automorphism $`f:I\cong I`$. No jump closure is imposed on either principal interval. We prove that this specific $`f`$ has a presentation computable in the fixed oracle $`Q^{(12)}`$.

Use [Slaman–Woodin, Effective Coding Theorem 3.2.2 and the proof of Theorem 4.1.7](https://math.berkeley.edu/~slaman/talks/sw.pdf#page=37). A finite tuple $`\bar p`$ of **actual** degrees below $`q'`$ codes a genuinely standard arithmetic copy together with the graph of the bijection taking its $`i`$-th numeral to the $`i`$-th canonical degree of the $`Q`$-presentation. For its numeral labels, use the actual independent columns of an ordinary 1-generic real computable in $`K`$, as in SW 3.2.3. Their literal representative list is therefore $`Q`$-computable because $`K\le q`$, and their distinctness as degrees is genuine. The fixed ordinary numerical tables on these labels and the graph $`i\mapsto[X_i]`$ supply $`Q`$-uniform lists of representative tuples for the finitely many typed relations. This is exactly the presentation notion in SW Definition 3.2.1 (a list of literal representative tuples, not a decision procedure for their Turing order). Apply Thm. 3.2.2 to each of the fixed finite relation roles with literal $`Q`$. The degree of every one of its parameters is at most $`q'`$. This is the representation proof of 4.1.7 with a specified bound for the preliminary code.

The transfer stays **literally local**. In the coding and decoding definitions, all searched rows of a code lie below finite joins of its parameters and field bounds; examples are the true common-lower tests below the displayed joins and the minimality tests on the displayed bounded region. SW Theorem 3.2.4 explicitly decodes the same relation on the full interval below a degree bounding the code. Therefore a code tuple in one of the two genuine full lower intervals is interpreted there exactly as in the ambient degrees, and transporting all actual parameters through $`\rho`$ transports its very same coded number-structure and degree graph. In particular $`\rho(\bar p)`$ codes the map taking the $`i`$-th standard numeral to the actual $`f`$-image of the originally listed degree. This uses only bounded code fields; no statement about arbitrary higher formulas in a principal interval is needed.

We next bound the actual degrees of the transported parameters. For each $`p_j`$ separately, choose a literal representative $`R_j`$ of $`\rho(p_j)`$. [SW Theorem 3.2.3 and Corollary 3.2.5](https://math.berkeley.edu/~slaman/talks/sw.pdf#page=40) give a genuine code for $`(\mathbb N,R_j)`$ below $`\rho(p_j)\vee K`$, and decoding a transported standard unary code takes at most five jumps of a bound of its parameters. The actual target contains $`K`$, because it contains $`I`$; hence it really contains this whole local code. Pull it back through $`\rho`$. Its source parameters are bounded by

```math
p_j\vee\rho^{-1}(K)\ \le\ q'
```

because $`\rho^{-1}(K)=f^{-1}(K)\in I`$, and all actual degrees of $`I`$ are bounded by $`q`$. The pullback codes the very same literal $`R_j`$. Therefore $`\rho(p_j)=\deg R_j\le q^{(6)}`$. This is the bounded one-way coding argument of SW 4.1.4: the target coordinates need not first be known arithmetic in a bound via closure.

Choose the literal $`Q^{(6)}`$ as an oracle for representatives of the finitely many $`\rho(p_j)`$, hardwiring actual reduction indices. SW Theorem 3.2.4 decodes the standard numeral graph in at most five further jumps of this oracle. The actual input canonical index supplies its numeral rank in the $`Q`$-presentation; follow the decoded successor graph that many times and read the graph output. Compare the resulting degree with the genuine output representative of any named canonical index (ordinary Turing equivalence below the fixed oracle is arithmetical). With the stated decoding bound this is already computable in $`Q^{(11)}`$; $`Q^{(12)}`$ is more than sufficient and avoids dependence on a convention about numerical presentation equivalences. This is an existence of an actual finite program for $`f`$, not uniform recovery of its index from unauthenticated charts.

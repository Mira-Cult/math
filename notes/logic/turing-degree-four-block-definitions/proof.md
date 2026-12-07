# Four-block proof

**Verification status:** internal independent mathematical review; not machine-verified or externally refereed. The chart machinery and the external blocking step are included in the [companion proof](chart-compiler.md).

## 1. Imported decoder and chart verifier

Use precisely [Sections 1–4 of the chart construction](chart-compiler.md): exact independent random numerical key roles selected with strong minimal covers and raw $`\Sigma_2`$ witnesses, sorted $`\Sigma_2`$ numerical tables and their typed complements, the double-cipher omitter, their $`\Pi_3`$ standardness verifier, and the $`\Sigma_2`$ arbitrary degree-output decoder. Use their finite subformula truth-table compiler: a fixed first-order arithmetic condition over standard indices and any fixed finite collection of supplied real-bit or relational tables can be checked in a $`\Pi_3`$ matrix, by adding truth table parameters for finitely many subformulas and checking the local existential/universal clauses. Before taking complements or using an existential witness these are genuine positive table decoders on typed labels. This is not a uniform numerical Tarski truth assumption.

Now use **three** charts, $`c=0,1,2`$, on the same standard numerical system, with real rows $`X_i^{(c)}`$, source jump ideals $`J_c=\{\deg X_i^{(c)}:i\in\omega\}`$, and actual target jump ideals $`I_c`$ specified by exact-pair guards. Each chart has its own $`\Sigma_2`$ degree map $`F_c(i,d)`$. Verify that it induces an order isomorphism $`f_c:J_c\cong I_c`$; isomorphic actual jump ideals are equal as sets by the absolute real-coding/decoding lemma in the earlier proof. As before, the initial row closure and published finite-jump row check force $`I_0=J_0=I_*`$, the true ideal of all arithmetical degrees. Two verified copy tables and literal ideal inclusions force $`f_2\supseteq f_1\supseteq f_0`$ on the actual nested ideals. There is no universal challenge variable in these conditions. Each of the finitely many chart/range and copy checks is the same $`\Pi_3`$ check already used for two charts. A true three-chart realization chooses the three actual lists and identity degree-output maps before jointly sampling the independent numerical keys. Neither numerical zero nor the least actual degree is a constant of the object language; its ordinary chart component is bound and checked.

For a fixed arithmetical real $`A`$ of degree $`a`$, include an initial row label $`i_A`$ whose bits agree with its fixed arithmetic specification, as in the five-block proof. Distinguish also an intermediate row label $`k_A`$ such that $`X_{k_A}^{(1)}=X_{i_A}^{(0)}`$; this can use the first copy table or a separate verified universal bit equality. This is only a statement about actual reals, not about their images under a chart.

## 2. One actual intermediate presentation names its own finite jumps

Choose an outer row label $`q`$ and let $`Q=X_q^{(2)}`$. Require its literal bits to encode a presentation of all the actual *intermediate source* rows. To make the indexing unambiguous, use three disjoint primitive-recursive address families:

```math
 Q(\mathrm{Bits}(i,n))=X_i^{(1)}(n),\qquad
 Q(\mathrm{Red}(i,j))=1_{\{X_i^{(1)}\le_T X_j^{(1)}\}},\qquad
 Q(\mathrm{First}(i))=1_{\{\mathrm{Can}(i)\}},
```

where

```math
 \mathrm{Can}(i)\ \Longleftrightarrow\
 \neg\exists j<i\,
      (X_i^{(1)}\le_T X_j^{(1)}\ \land\ X_j^{(1)}\le_T X_i^{(1)}).
```

These may be implemented with one standard primitive-recursive pairing function and three tags. This is a finite numerical condition on the actual certified bit and reducibility tables; its numerical address computation and $`\mathrm{Can}`$ are ordinary arithmetical subformulas. It can therefore be checked in the same $`\Pi_3`$ verifier. The auxiliary bit arrays are included only to make a presentation computable in $`Q`$ immediate; they are verified, not supplied as presumptively correct labels. The increasing list of $`\mathrm{Can}`$ indices is $`Q`$-computable, with one representative of each degree in $`J_1=I_1`$. Restricting the bit and reducibility arrays to that list gives a presentation in the sense required by Slaman–Woodin. The real $`Q`$ itself is a literal real of the outer source chart, so $`\deg Q\in J_2=I_2`$.

Include another total numerical row table $`u(n)`$ into the **outer** source chart. Require $`X_{u(0)}^{(2)}=Q`$, and require $`X_{u(n+1)}^{(2)}=(X_{u(n)}^{(2)})'`$ by the same validated arithmetic jump table used for the initial arithmetic ladder. Verify base equality by a separate universal bit-equality clause with positive row-table guards, and recursion by universal implication on true successor and the positive row table. These are $`\Pi_3`$. Thus the oracle in row $`u(n)`$ is the true $`Q^{(n)}`$ for **every actual finite** $`n`$. This is a countable sequence of rows; it is not asserted that a real combining all the $`Q^{(n)}`$ belongs to any of the ideals.

Mark an intermediate row $`i`$ when its degree belongs to $`I_*`$. A finite numerical predicate for this is

```math
  \mathrm{ArithIndex}(i)\quad\Longleftrightarrow\quad
  \exists j\,(X_i^{(1)}\equiv_T X_j^{(0)}).
```

It reads both row-bit tables and the ordinary uniform numerical formula for cross-chart Turing equivalence, not a test of the images under the chart. The initial true source has exactly the arithmetical degrees, so this predicate marks exactly the desired class and is invariant under duplicate representatives.

## 3. The new arithmetic exclusion

For numbers $`e,n`$ write $`E_{e,n}(i,j)`$ for output 1 of $`\Phi_e^{X_{u(n)}^{(2)}}`$ on the numerical pair $`\langle i,j\rangle`$, using the standard oracle computation formula. Let $`\mathrm{Bad}(e,n)`$ be the following **single finite arithmetic condition** on the supplied standard numerical structure.

1. The indicated program is a total binary characteristic function on all numerical pairs, and $`E_{e,n}`$ relates canonical indices only.
2. On the canonical indices of the intermediate list its graph is a bijective function. Explicitly require one and only one canonical output for each canonical input, and one and only one canonical input for each canonical output.
3. For any two graph pairs $`(i,j),(i',j')`$, $`X_i^{(1)}\le_T X_{i'}^{(1)}`$ iff $`X_j^{(1)}\le_T X_{j'}^{(1)}`$. Also for each graph pair require $`\mathrm{ArithIndex}(i)\leftrightarrow\mathrm{ArithIndex}(j)`$.
4. There is a graph pair $`(i,j)`$ for which $`X_i^{(1)}\equiv_T X_{k_A}^{(1)}`$ and $`X_j^{(1)}\not\equiv_T X_{k_A}^{(1)}`$.

All statements quantify over numbers, not over degree variables in their mathematical specification. The inputs $`e,n`$ are ordinary numeric variables in a fixed oracle-machine formula, not indices selecting an unbounded family of external first-order formulas. Complements of numerical subformula tables include the negative equivalence test and the clause rejecting $`\mathrm{Bad}`$. Use the finite syntax compiler of Section 1 to check the actual arithmetic sentence

```math
                      \neg\exists e,n\ \mathrm{Bad}(e,n).
```

This is a $`\Pi_3`$ pure-order condition on the enlarged chart. It excludes precisely an automorphism of $`J_1=I_1`$ which is arithmetic in $`Q`$, preserves $`I_*`$ as a set, and moves $`a`$. The forward direction uses standardness, literal rows, and graph checks; the converse uses Post's theorem that any relation arithmetic in $`Q`$ is computable in $`Q^{(n)}`$ for some finite $`n`$. If an arithmetical-in-$`Q`$ presentation is given in a different numbering or by a $`Q`$-arithmetically given sequence of pairs of representative reals, convert its graph to this canonical numbering: $`(i,j)`$ belongs iff an enumerated representative pair is respectively Turing-equivalent to $`X_i^{(1)},X_j^{(1)}`$. The conversion is arithmetic in $`Q`$ because the presentation is arithmetic in $`Q`$, the $`X_i^{(1)}`$ columns are $`Q`$-computable uniformly, and oracle Turing equivalence is arithmetic uniformly. Restrict to canonical indices and set the bits off the canonical product equal to zero. No effective upper bound on the finite jump number for a given automorphism is needed.

## 4. Soundness and existence of the certificate

Let $`V_a(\bar C)`$ be the combined $`\Pi_3`$ condition from Sections 1–3 (including the certification of the fixed real $`A`$). In every accepted chart, $`f_2`$ is an actual automorphism of $`I_2`$ restricting to $`f_1`$ on the actual $`I_1`$. The actual $`I_1`$ contains $`0'`$ because it contains $`I_*`$; $`I_2`$ is a jump ideal and contains the actual degree of $`Q`$. Apply [Slaman–Woodin Theorem 4.1.7](https://math.berkeley.edu/~slaman/talks/sw.pdf#page=49) with its smaller ideal $`I=I_1`$, larger jump ideal $`J=I_2`$, and real presentation oracle $`Q`$. In particular their proof's required jump ideal generated by $`\deg Q`$ lies inside $`I_2`$. It follows that the **specific** automorphism $`f_1`$ has a presentation arithmetic in $`Q`$. It preserves $`I_*=I_0`$ because it extends $`f_0:I_0\cong I_0`$. The arithmetic exclusion therefore forces $`f_1(a)=a`$, and hence $`f_0(a)=a`$. This is the step that prevents a fake chart with a correct arithmetic enumeration but the wrong true degree for the distinguished row.

For existence use the **external** blocking-degree argument in the five-block proof, for this $`a`$. There is a degree $`z_*`$ such that no true automorphism of a countable jump ideal containing $`I_*`$ and $`z_*`$, preserving $`I_*`$ as an automorphism, can move $`a`$, provided the argument is applied to initial restrictions extendible over the fixed presentation degree $`p\le z_*`$. Explicitly, for every such restricted map, its extension over a jump ideal containing $`p`$ bounds it to one countable family by Slaman–Woodin 4.1.4 and 4.1.7. Every member moving $`a`$ is nonpersistent by Slaman–Woodin 4.4.3 and rigidity; take a countable join of the resulting blocking degrees and $`p`$. We only need the conclusion for a jump-closed intermediate ideal.

Take actual $`I_1`$ the jump ideal generated by $`z_*`$. Take any true row enumeration and the resulting actual real $`Q`$ with the bit schema of Section 2. Set $`I_2`$ equal to the jump ideal generated by $`\deg Q`$. It contains $`I_1`$ because every intermediate row is $`Q`$-computable, and contains all actual finite jumps of $`Q`$. Use identity maps on the three ideals, actual enumerations of all representative reals as rows, and the truthful table and cipher constructions inherited from the five-block proof. There is no automorphism of $`I_1`$ preserving $`I_*`$ that moves $`a`$, so the arithmetic exclusion is true, regardless of its presentation. This yields an accepted $`V_a`$ witness. The choice of $`z_*`$, $`Q`$, or particular numeral labels is made only to prove existential realizability. No such degree or real is named by the parameter-free formulas.

## 5. Exact four-block prefixes

An existential-first singleton formula is

```math
      \exists\bar C\,\bigl[V_a(\bar C)\land F_0(i_A,x)\bigr].
```

An existential-first formula for its **complement** is

```math
      \exists\bar C\,\bigl[V_a(\bar C)\land\neg F_0(i_A,x)\bigr].
```

The same soundness and existence apply to both: every accepted chart sends the fixed initial row class $`a`$ to exactly $`a`$, and at least one is accepted. Here $`F_0`$ is $`\Sigma_2`$ and its negation $`\Pi_2`$, both of which can be conjoined with the $`\Pi_3`$ verifier without increasing the three internal blocks. The fully compiled prefixes of both formulas are $`\exists\,\forall\,\exists\,\forall`$. Negating the second gives the desired $`\Pi_4`$ singleton, with literal prefix $`\forall\,\exists\,\forall\,\exists`$. The only free variable is $`x`$, and the four-block bound is independent of the arithmetical formula specifying $`A`$.

## 6. Effective compilation from a $`\Delta^0_2`$ index

Fix a standard index system for partial computable functions of two natural-number arguments. An index $`e`$ is valid for this input convention if its function $`f_e(n,t)`$ is total, binary-valued, and converges as $`t\to\infty`$ separately for each $`n`$. Let $`A_e(n)=\lim_t f_e(n,t)`$. Use the fixed elementary computation predicate $`\operatorname{Halt}(e,n,t,z,b)`$ for a halting computation with finite transcript $`z`$ and output $`b`$. In the arithmetic part of §1, substitute the formula

```math
 \exists s\,\forall t\ge s\,\exists z\ \operatorname{Halt}(\overline e,n,t,z,1)
```

for the intended real's $`1`$-bit predicate. Here $`\overline e`$ is a standard arithmetic numeral inside the interpreted arithmetic, not a degree parameter. On a valid index this formula holds exactly when $`A_e(n)=1`$. Its complement specifies the other bit. The same construction works for an index of a total binary oracle computation in $`0'`$, by compiling its arithmetic computation predicate with $`0'`$ interpreted as the halting set.

The syntactic steps are uniform: build the arithmetic bit formula, add its finite subformula tables and their local verification clauses, instantiate the chart formulas, combine the matrix with the wrong-output test, and negate and put in prenex form as in §5. The chart compiler introduces a finite number of variables effectively from the finite input syntax. Its degree-quantifier bound remains four. On every integer input the syntactic algorithm halts; the singleton assertion is guaranteed on valid inputs only. It need not decide which indices are valid or whether two indices represent the same degree. Their output formulas can differ while defining the same singleton.

In particular, neither an effective solution of the arithmetic exclusion nor an effective search for an intermediate blocking ideal, its presentation oracle, or its correct numerical labels is needed. These objects witness the existential chart in the correctness proof; the formula generator does not compute any of them.

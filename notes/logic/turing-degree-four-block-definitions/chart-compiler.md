# Chart construction and blocking lemma

This appendix supplies the coding, three-block verification, and blocking-ideal lemmas used in the [four-block proof](proof.md). These arguments were first organized as a five-block proof. The public four-block result uses the same chart machinery with one additional chart and a different exclusion test.

## 1. Exact positive selectors for independent random keys

For a degree tuple $`g_1,g_2`$ let

```math
W(t;g_1,g_2):=\exists v\left[v\nleq t\ \land\
\bigwedge_{j=1}^2\forall u\,((t\le u\land g_j\le u)\to v\le u)\right].
```

This is a $`\Sigma_2`$ formula for a nontrivial common lower degree of the two joins. [Slaman–Woodin, *Definability in Degree Structures*, Lemma 3.1.7](https://math.berkeley.edu/~slaman/talks/sw.pdf#page=30) gives, for any countable antichain $`E`$ and bound $`a`$, a pair of degrees such that $`W`$ holds at each $`t\in E`$, and for $`t\le a`$ it can hold only when some member of $`E`$ is $`\le t`$. For empty desired $`E`$ take both parameters to be actual 0, making $`W`$ false.

Use countably many independent fair binary reals $`G_{r,n}`$, with finitely many roles $`r`$ and $`n\in\omega`$. Reserve some other independent fair real sequences for statements below. Let $`g_{r,n}=\deg G_{r,n}`$, $`b_*=\deg(\bigoplus_{r,n}G_{r,n})`$. Almost surely:
1. every $`G_{r,n}`$ is 2-random, and the degree family is independent under finite joins;
2. every $`g_{r,n}`$ has a strong minimal cover $`t_{r,n}\nleq b_*`$.

For (2), [Barmpalias–Lewis(-Pye), *Measure and cupping in the Turing degrees*, Theorem 1.1](https://eprints.illc.uva.nl/id/eprint/409/1/PP-2011-05.text.pdf#page=2) gives a strong minimal cover of every 2-random degree. Here "strong" means that $`g<t`$ and **every** $`u<t`$ satisfies $`u\le g`$. Hold a single 2-random $`G=G_{r,n}`$ fixed and fix any real $`T`$ representing one such cover. The remaining joined tape is fair and independent; since $`T\nleq_T G`$, the probability that this tape joined to $`G`$ computes $`T`$ is zero. The relativized cone-null fact used here follows by taking one oracle functional with positive probability of outputting $`T`$, then a finite cylinder with conditional probability $`>1/2`$; relative to $`G`$, a search for a $`>1/2`$ majority of convergent bit computations computes every bit of $`T`$. The statement that reals $`T,G`$ have the strong-cover relation is arithmetical: every strict subdegree of $`T`$ has a representative $`\Phi_e^T`$ for some natural program $`e`$; require such representatives to be computable from $`G`$. Therefore existence of a real $`T`$ giving the strong cover and avoiding the joined tape is analytic, hence universally measurable; its bad sections over each fixed 2-random $`G`$ are null by the previous argument. Apply Fubini in the completed product and take the countable intersection. For finite-join independence, condition on all the other tapes and use the countability of the sets computable by their join. Distinct numerical roles use disjoint random keys.

Each $`t_{r,n}`$ is minimal outside the principal ideal below $`b_*`$, because every proper predecessor is below $`g_{r,n}`$. Distinct keys cannot have the same strong cover, because the greatest proper predecessor is unique. Therefore the covers form a countable antichain. Take a common bound $`a`$ of the covers, and for each role $`r`$ a separate raw $`W_r`$ code for just its covers, guarded by $`t\le a`$. The pure-order formula

```math
 N_r(x):=\exists t\,[x\le b_*\land t\le a\land t\nleq b_*
           \land W_r(t)\land \operatorname{SC}(t,x)]
```

is $`\Sigma_2`$, since $`\operatorname{SC}(t,x)`$ is the $`\Pi_1`$ condition $`x<t\land\forall u(u<t\to u\le x)`$. It selects **exactly** the literal $`g_{r,n}`$ in the genuine chart: $`W_r(t)`$ produces a wanted $`t_{r,n}\le t`$; if it is a strict predecessor, $`\operatorname{SC}(t,x)`$ puts it below $`x\le b_*`$, contradiction; hence $`t=t_{r,n}`$, whose greatest strict predecessor is $`g_{r,n}`$. Conversely its own cover witnesses membership. In trial charts $`N_r`$ may select different degrees, but always selects a countable set, as $`N_r(x)`$ implies $`x\le b_*`$. No random or strong-cover correctness is assumed of arbitrary parameters beyond the literal formulas.

## 2. Positive sorted arithmetic relations and actual arbitrary-degree outputs

For each chosen numerical argument signature use distinct role copies for the different positions. In true charts align the role copies by the common index $`n`$. For arbitrary trial charts carry a positive code for each copy map from the main sort to its other role copy and vice versa, and test totality, single-valuedness and both inverse laws. For a table $`R`$ on distinct roles, form the antichain of true joins of the wanted tuples of key degrees; use raw $`W_R`$ on it with bound $`b_*`$. Relational membership is

```math
 \bigwedge_j N_{r_j}(x_j)\land
 \exists j\,[\operatorname{Join}(\bar x,j)\land j\le b_*\land W_R(j)].
```

For fixed arity $`\operatorname{Join}`$ is genuinely $`\Pi_1`$ in pure order. By finite-join independence a selected tuple join below another tuple join of the same signature must be the same tuple join, with roles fixing its order. The decoder is $`\Sigma_2`$ and exact. Independently code the complementary table on the same typed tuple space, and check coverage and disjointness there. Use a single main sort for standard numbers, including row indices (which are numbers). To reduce any duplicated-role occurrence to sorted arguments, existentially pick its copies in the required roles using the positive total copy graph, then use the corresponding sorted table decoder. This is still positive $`\Sigma_2`$. The complementary sorted table yields the correct complementary single-sort predicate under the rail guards and copied-data validation. Each relation has a fixed finite arity; only finitely many roles are needed.

There is also a genuine $`\Sigma_2`$ **degree-output** map on the main keys. Given any fixed list of actual real representatives $`D_i`$ bounded in degree by $`b_D=\deg B_D`$, take $`H=\bigoplus_i(G_{0,i}\mathbin{\mathrm{xor}}D_i)`$. For each fixed $`i`$, $`G_{0,i}\oplus H\equiv_T D_i\oplus H`$ because $`i`$ can be hard-coded and its corresponding column read. Conditional on the entire fixed target list, $`H`$ is fair. Almost surely, simultaneously for each $`i`$ and each real $`Y\le_T B_D`$ not computable by $`D_i`$, $`Y\nleq_T D_i\oplus H`$, by the same cone-null lemma and countability. Thus the genuine meet exists and

```math
 (g_{0,i}\vee\deg H)\wedge b_D=\deg D_i.
```

This uses literal keys from Section 1, **not** arbitrary supersets or approximate representatives. In trial charts the syntactic decoder

```math
 F(i,d):=N_0(i)\land\exists j\,[\operatorname{Join}(i,h,j)\land
                                      \operatorname{Meet}(j,b_D,d)]
```

is $`\Sigma_2`$, since both checks inside the existential are $`\Pi_1`$. We validate it as a map below; it need not yield an output for a trial chart until its totality is checked.

### The $`\Sigma_2`$ omitter graph

A true omitter for $`g_{0,i}`$ is $`o_i=\deg O_i`$ where $`O_i=\bigoplus_{j\ne i}G_{0,j}`$. It bounds all other main labels but not $`g_{0,i}`$. To name the graph with positive $`\Sigma_2`$ complexity, use an additional independent fair bank $`U_i`$. Put

```math
 H_1=\bigoplus_i(G_{0,i}\mathbin{\mathrm{xor}}U_i),
 \quad H_2=\bigoplus_i(U_i\mathbin{\mathrm{xor}}O_i),
 \quad b_U=\deg\bigoplus_i U_i,\quad b_G=\deg\bigoplus_i G_{0,i}.
```

Condition on the complete $`U`$ bank in the first cipher. Its meet at $`b_U`$ is $`\deg U_i`$. Condition on the complete $`G`$ bank in the second cipher. Its meet at $`b_G`$ is $`o_i`$. The two almost-sure assertions hold simultaneously without any claim that the ciphertexts are independent. Write $`\mathrm{Sep}(i,o)`$ for this composed literal join/meet circuit with all intermediate degree witnesses existentially supplied and all join/meet predicates $`\Pi_1`$. This is $`\Sigma_2`$. Trial charts check

```math
 \forall n\,\bigl(N_0(n)\to\exists o(\mathrm{Sep}(n,o)\land n\nleq o)\bigr)
```

and

```math
 \forall n,m,o\,\bigl((N_0(n)\land N_0(m)\land
 \mathrm{Sep}(n,o)\land m\ne n)\to m\le o\bigr).
```

Thus every missing label of any subset of the main rail has an omitter bounding all that subset's finite joins. A [Spector exact pair for its generated ideal](https://eprints.lse.ac.uk/69569/1/search%20for%20natural%20definability_final.pdf) codes precisely the subset on the rail by the quantifier-free condition $`x\le p\land x\le q`$. This implication applies to arbitrary accepted charts, not only the independent-random true chart.

## 3. Normal-form rules and standardness

The following are literal pure-order prenex bounds, with chart parameters free. Joins and meets are $`\Pi_1`$. Universal closures of finite Boolean combinations of $`\Sigma_2`$ atoms and quantifier-free tests are $`\Pi_3`$: take conjunctive normal form, and use that in each clause the positive $`\Sigma_2`$ disjuncts can be grouped, as can the negative $`\Pi_2`$ disjuncts. The clause is $`\Pi_3`$ by padding and merging prefixes; the outer universals join its initial block. Ordinary local existential obligations are of the form $`\forall u(\alpha(u)\to\exists v\,\beta(u,v))`$ with both $`\alpha,\beta`$ $`\Sigma_2`$, and are $`\Pi_3`$ exactly. Indeed $`\forall u((\exists a\forall b A)\to(\exists c\forall d B))`$ becomes $`\forall u,a\exists b,c\forall d(\neg A\lor B)`$, absorbing $`\exists v`$ in the consequent. Independent complementary positive arithmetic tables let a local obligation impose a negative arithmetic fact without introducing a negative test inside a required existential witness. Range and functionality invariants that contain negative $`F`$ remain wholly universal. Quantifier-free order guards do not change these counts. Conjunction and padding always use the nonempty full degree structure.

Test the main zero label and the successor table: zero is on the rail; successor is total, single-valued, injective, and does not have zero in its image; every nonzero label has a predecessor. These are local checks just counted. Reject the witness

```math
 \exists p,q,n\,\bigl[N_0(n)\land z_N\le p,q
   \land\neg(n\le p,q)\land
   \forall u,v\,((N_0(u)\land N_0(v)\land S(u,v)\land u\le p,q)
                    \to v\le p,q)\bigr].
```

Here $`z_N`$ is the numerical zero, not the ambient degree 0. Its matrix's universal conjunct is $`\Pi_2`$ since the combined positive guard is $`\Sigma_2`$; the single positive $`N_0(n)`$ only adds a $`\Sigma_2`$ conjunct after the leading existential, so the displayed witness is $`\Sigma_3`$. Its negation is the desired $`\Pi_3`$ check. If the finite successor orbit of $`z_N`$ is proper in a trial chart meeting the omitter checks, an exact pair represents that precise inductive subset, yielding a banned witness. Thus this is the actual standard $`\omega`$, including the claimed role copies. In genuine charts standard induction holds for any restrictions of exact pairs.

Use positive and complementary sorted tables for addition, multiplication and the finite arithmetic syntax needed below. Test arithmetic functions by local functionality/totality and their ordinary zero/successor recursions. For each fixed arithmetic sentence or formula involving bits of real rows (equality, Turing reducibility, oracle computations, total binary output, empty row, join of rows, jump of a row, and a fixed arithmetic formula for the intended real), introduce positive and complement truth tables for every subformula in this *finite* list. An existential truth clause requires a witnessed positive subformula when the existential is asserted, and the reverse implication holds for every potential witness; a universal truth clause uses the dual rule/complement. Atomic clauses use the declared arithmetic operations, row bits, and equality after the verified copies. Because the model is externally standard, finite induction on syntax proves truthful semantics without assuming a global truth or satisfaction set. All syntax checks are of the local types above, hence $`\Pi_3`$.

## 4. Acceptance conditions for a pair of charts

Choose an actual arithmetic formula $`A(n)`$ for the characteristic function of a fixed real of the degree to be defined, and call that degree $`a`$. The two charts use the same standard numbers and may use separate real-row bit tables. Denote their actual rows by $`X_i^{(c)}`$, $`c=0,1`$.

**Source jump ideals.** For each $`c`$, require an empty row, closure under row join and row jump, and closure under all total binary outputs of Turing programs from any row. The relevant finite arithmetic conditions are among the validated truth tables of Section 3; the closure rules themselves are local universal/existential obligations whose required outputs use positive tables. For example, for every row and every oracle program, a true Boolean-totality predicate implies the existence of a row representing its output, according to the validated arithmetic output table. Then $`J_c=\{\deg X_i^{(c)}:i\in\omega\}`$ is an actual countable jump ideal, and every real of a degree in $`J_c`$ is a row because all reducible output sets must occur. To limit the initial source $`J_0`$ to the arithmetical degrees, require a total numerical row-valued table $`j(n)`$ with $`j(0)`$ an empty row and $`X_{j(n+1)}^{(0)}`$ the Turing jump of $`X_{j(n)}^{(0)}`$. The function/successor applications are tested by universal implication with positive guards. Require for every initial row $`i`$ a number $`n`$ and row $`j`$ satisfying $`j(n)=j`$ and actual reducibility $`X_i^{(0)}\le_T X_j^{(0)}`$ through the arithmetic tables. This is a local $`\Pi_3`$ clause; it says all rows are arithmetic, and closure proves the reverse inclusion. No pure-order $`\forall d`$ test of equivalence with arithmetic-in-0 is used.

**Target jump ideals.** Let $`I_c(d)`$ be the quantifier-free guard $`d\le p_c\land d\le q_c`$, with a designated degree least element $`o`$ checked by $`\forall d\,o\le d`$. Such a guard automatically cuts out a nonempty countable downward-closed join ideal, for all parameters. To ensure jump closure, use the actual pure-order arithmetic-in predicate from [Arslanov–Lempp–Shore, *Interpolating d-r.e. and REA degrees between r.e. degrees*, p. 3](https://richardashore.github.io/papers/pdf/int122.pdf#page=3), quoting Jockusch–Shore. Let $`C(v,w)`$ assert $`v\le w`$ and that for every $`z\ge v`$, $`z\vee w`$ is not a strict minimal cover of $`z`$. Encode as

```math
 v\le w\ \land\ \forall z,j[(z\ge v\land\operatorname{Join}(z,w,j))
                       \to(j=z\lor\exists u(z<u<j))].
```

This is $`\Pi_2`$. Then $`u`$ is arithmetic in $`v`$ iff there are $`j,w`$ with $`\operatorname{Join}(u,v,j)`$, $`j<w`$, and $`C(v,w)`$. The strict witness matches the cited theorem. Thus the needed closure check is

```math
 \forall v,u,j,w[(I_c(v)\land\operatorname{Join}(u,v,j)
                           \land j<w\land C(v,w))\to I_c(u)].
```

It is $`\Pi_3`$, since all arithmetic witnesses were brought into the universal guard and $`C`$ is $`\Pi_2`$. It is exactly closure under arithmetic-in (downward, join and jump closure imply it, and it includes the first jump).

**Degree charts.** For each $`c`$, use its own $`h_c,b_{D,c}`$ in the $`\Sigma_2`$ decoder $`F_c`$ of Section 2. Check that it is total on the main rail, single-valued there, lands in $`I_c`$, and is onto $`I_c`$. The clauses demanding an output $`d`$ or an index $`i`$ use only positive $`F_c`$ and a positive rail or quantifier-free $`I_c`$ in the existential consequent. Single-valuedness and range checks are wholly universal. Check for all $`i,i',d,d'`$ if $`F_c(i,d)`$ and $`F_c(i',d')`$, then $`d\le d'`$ iff $`X_i^{(c)}\le_T X_{i'}^{(c)}`$ according to the validated numerical table. This is a wholly universal Boolean test, so $`\Pi_3`$. It induces a genuine isomorphism $`f_c:J_c\longrightarrow I_c`$ on degrees (equivalent rows have the same image, and conversely). We do **not** require injectivity on the real-row indices.

**Actual equality lemma.** Isomorphic jump ideals are equal as underlying sets of full degrees. If $`f:J\cong I`$ and $`y\in J`$, take a real $`Y`$ of $`y`$ and a genuine [Slaman–Woodin code](https://math.berkeley.edu/~slaman/talks/sw.pdf#page=40) for $`Y`$ with parameters below $`y\vee0'`$, hence in $`J`$ (Theorem 3.2.3). The specific bounded antichain/finite-join code predicates are absolute in a downward closed ideal with joins: the join lies in the ideal, a common-lower witness lies below it, and a candidate for minimality only ranges below its subject. Thus $`f`$ transports the coded standard successor structure and set $`Y`$ unchanged, with each natural recovered by finitely many successor steps from its labelled zero. By the Decoding Lemma 3.2.4, $`Y`$ is arithmetic in a bound for the finitely many image parameters, which can be taken inside $`I`$. Consequently $`y\in I`$. Apply the same reasoning to $`f^{-1}`$. This proves only equality of ideals, not identity of $`f`$. Here it makes each $`f_c:I_c\cong I_c`$ an actual automorphism, and $`I_0=J_0`$ is the fixed initial ideal $`I_*`$ of all arithmetical degrees.

**Extension.** Require $`I_0\subseteq I_1`$ by a universal order test and $`z\in I_1`$ by the literal guard, for the actual challenge degree $`z`$. Add a positive numerical copy table $`\mathrm{Copy}(i,j)`$ total from the initial rows to the later rows. Universally check $`\mathrm{Copy}(i,j)`$ implies all corresponding bits of the two rows equal, by one clause universally quantified over $`i,j,n`$. In a separate universal implication, $`\mathrm{Copy}(i,j)\land F_0(i,d)\land F_1(j,e)`$ implies $`d=e`$. Totality uses only positive copy predicates. Hence $`f_1`$ really extends $`f_0`$.

**Distinguished row.** Supply a main label $`i_A`$ in the chart tuple and validate its initial-row bits against the certified arithmetic table for the fixed formula $`A(n)`$. Do not identify it with a row number by an arithmetic code guessed in the trial chart. The verified equality of real bits makes $`\deg X_{i_A}^{(0)}=a`$. Denote by $`V(z,\bar C)`$ all acceptance conditions just listed, with $`i_A`$ among the component parameters. They form one $`\Pi_3`$ matrix by the normal-form rules. The degree equality test for the image of $`a`$ is the declared $`F_0(i_A,x)`$, a $`\Sigma_2`$ formula with these parameters.

## 5. True realizability and external killing degree

For any $`z`$, take actual $`I_0=J_0=I_*`$, and actual $`I_1=J_1`$ the countable jump ideal generated by $`z`$ (includes all arithmetical degrees). More generally one can use the jump closure of one degree bounding any specified countable bank. Pick true real-row enumerations of all representatives and fix true output reals representing their degrees under the identity. Choose actual Spector exact pairs for the two target ideals. Choose all the independent key roles jointly before any encoding. By Sections 1–2 one can fix one sample satisfying simultaneously the strong-cover outside-$`b_*`$ property, independence of sorted tuples, both exact degree-output maps for the fixed target lists, and both stages of the omitter cipher. The corresponding exceptional events are null, so no independence among those events is needed. Code the actual numerical copy and truth tables, actual extension copy table, and indicated actual real row. This yields a true accepted identity chart for every $`z`$, with $`F_0(i_A,a)`$.

Externally fix a single real presentation $`P`$ of the true $`I_*`$, writing $`p=\deg P`$; for example use a real uniformly enumerating representatives of its countably many degrees. Any accepted $`f_0`$ that admits an actual jump-ideal extension over $`p`$ belongs to a countable set. Indeed if $`g:K\cong K`$ is such an extension and $`p\in K`$, then the jump ideal $`J_P`$ generated by $`p`$ lies in $`K`$; as $`g(0')`$ and $`g^{-1}(0')`$ lie in $`I_*\subseteq J_P`$, Slaman–Woodin 4.1.4 restricts $`g`$ to an automorphism of $`J_P`$. Their Theorem 4.1.7 says $`f_0`$ is arithmetically presented in the **same** real $`P`$. There are only countably many such presentations. None of these $`f_0`$ moving $`a`$ is persistent, by Slaman–Woodin Definitions 4.1.1, Theorem 4.4.3 (using $`0'\in I_*`$) and [rigidity of the full Turing degrees](https://github.com/openai/math/blob/main/preprints/Rigidity-of-the-Turing-degrees-September-24-2026/paper.pdf). For each that moves $`a`$ choose one blocking degree $`z_f`$ over which it has no automorphism extension to a countable ideal. Take one actual degree $`z_*`$ above $`p`$ and all these countably many blockers. Then every accepted initial automorphism with an extension over $`z_*`$ fixes $`a`$. This external selection does not add an object-language parameter or predicate, and the blocking degree is used only to prove that an accepted chart exists.

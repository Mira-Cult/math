# Bounded coordinate deletion removes all growth restrictions from the minimal-degree bushy split

The point is a branching lemma with no dependence on the number of current stems, or the size of any alphabet. In particular, for every computable function $`h:\omega\to\omega`$ with $`h(t)\ge2`$ and $`h(t)\to\infty`$, and every $`x:\omega\to\omega`$ (no computability assumption), there exists $`G`$ of nonzero minimal Turing degree with

```math
G(t)<h(t),\qquad G(t)\ne x(t)\qquad (t\in\omega).
```

Taking $`x(t)=\Phi_t^X(t)`$ when defined, extended arbitrarily, answers [Khan–Miller, Question 5.11](https://people.math.wisc.edu/~jsmiller8/Papers/bushy_trees.pdf#page=18) for any oracle $`X`$. This is a proposed mathematical result, not a priority claim. The construction uses the delayed splitting method of Khan–Miller §5 and the random **output** partition idea of [Lu Liu, Lemmas 2.11–2.13](https://arxiv.org/pdf/2612.10667#page=12). The change is to exploit the sharp-threshold alternative on the set of colors, rather than request one more disjoint support for every factor of two in the number of stems.

A second application gives one actual minimal auxiliary with an unordered halting-prefix bank for *any* tape. We distinguish this from traceability of its whole join.

## 1. A bounded coordinate deletion lemma

For every $`\delta>0`$ there is an integer $`M=M(\delta)`$ with the following property. If $`\mathcal F\subseteq 2^E`$ is an increasing family on an arbitrary **finite** set of coordinates $`E`$, and a uniform random subset belongs to it with probability $`\le 1-\delta`$, there is $`J\subseteq E`$ of size at most $`M`$ such that

```math
\Pr_{1/4}(V\in\mathcal F\mid V\cap J=\varnothing)<1/4.       \tag{1}
```

Here $`\Pr_s`$ includes each coordinate independently with probability $`s`$. No computability of the family is needed.

We supply the short influence argument, including the required uniformity in $`s`$. For a monotone Boolean function $`f`$ on the remaining coordinates, write $`P(s)=\mathbb E_s f`$ and $`I_i(s)=\mathbb E_s(f(x_{i=1})-f(x_{i=0}))`$. Differentiating the multilinear extension on the diagonal gives $`P'=\sum_i I_i`$. Uniformly in $`1/4\le s\le1/2`$:

```math
P(s)\in[1/4,1-\delta],\qquad P'(s)\le16
   \quad\Longrightarrow\quad \max_i I_i(s)\ge c(\delta)>0.        \tag{2}
```

For completeness here is a KKL proof. In the orthonormal product basis of the standardized bits $`X_i=(x_i-s)/\sqrt{s(1-s)}`$, write $`\widehat f(D)`$ for the coefficients. Since the bit derivative $`f(x_{i=1})-f(x_{i=0})`$ is zero or one,

```math
\sum_{D\ni i}\widehat f(D)^2=s(1-s)I_i,\qquad
 \sum_D |D|\widehat f(D)^2\le4.
```

Let $`T_\rho`$ multiply degree-$`d`$ coefficients by $`\rho^d`$. At $`\rho=1/4`$ it is a contraction $`L^2\to L^4`$: for one bit expand $`\mathbb E(a+\rho bX)^4`$, using $`|X|\le2`$, $`\mathbb EX=0`$, $`\mathbb EX^2=1`$, $`|\mathbb EX^3|\le2,\ \mathbb EX^4\le4`$, and $`2|ab^3|\le a^2b^2+b^4`$ to bound the result by $`(a^2+b^2)^2`$. Tensorization follows by induction: write $`f=f_0+X f_1`$ in the last coordinate and apply the one-bit estimate to $`T_\rho f_0,T_\rho f_1`$, then the triangle inequality in $`L^2`$ on their squares. By duality $`T_\rho:L^{4/3}\to L^2`$ is a contraction as well. Applying it to each bit derivative gives

```math
\sum_{1\le|D|\le d}\widehat f(D)^2
 \le 16^{d-1}s(1-s)\sum_i I_i^{3/2}
 \le 4\cdot16^{d-1}\sqrt{\max_i I_i}.
```

Degrees $`>d`$ contribute at most $`4/(d+1)`$; variance is at least $`\delta/4`$. Fixing $`d`$ accordingly proves (2).

Start with no deleted coordinates, and write $`P`$ for the probability of the current family with all deletions set to zero. If $`P(1/4)\ge1/4`$, choose $`s\in[3/8,1/2]`$ with $`P'(s)\le16`$ and $`P(s)-P(s-a)\le c/8`$, where $`0<a<1/8`$ depends only on $`c=c(\delta)`$. Indeed the first test fails on a set of length at most $`1/16`$, and the integral of the latter difference is at most $`a`$ by monotonicity and $`0\le P\le1`$; take $`8a/c<1/16`$. Deleting one coordinate given by (2) lowers $`P`$ at $`s`$ by $`sI_i(s)\ge c/4`$. By monotonicity of both the old and the new probabilities, throughout $`[s-a,s]`$ it lowers $`P`$ by at least $`c/8`$. Thus every step decreases $`\int_{1/4}^{1/2}P(u)\,du`$ by at least $`ac/8`$. This bounds the number of deletions independently of $`E`$, proving (1).

## 2. Finite alphabets, bushes and conditions

Fix a base real $`W`$. At level $`t`$ use any nonempty finite alphabet $`D_t`$, with a monotone integer cost $`c_t`$ on subsets, vanishing on the empty set, at most one on singletons, and subadditive under union. Alphabets and costs are uniformly $`W`$-computable. Write $`\Omega=\prod_t D_t`$; finite strings always use the corresponding initial alphabets. A finite rooted tree above $`\sigma`$ is $`b`$-bushy if the immediate successor set of each nonleaf $`\tau`$ has cost at least $`b(|\tau|)`$. A set of strings is $`b`$-big above $`\sigma`$ if it contains all leaves of such a tree; otherwise it is $`b`$-small. A single root is permitted as a witness. Thresholds are positive integer functions, not necessarily monotone.

We record the elementary rules used below.

* Leaf witnesses concatenate. If $`E`$ is $`b`$-small and $`F`$ is $`d`$-small above a root, then $`E\cup F`$ is $`(b+d)`$-small: label the leaves of a putative witness by one of the two sets and propagate labels upward by subadditivity at each node.
* The roots above which an upward set $`B`$ is $`g`$-big, together with all extensions of those roots, still form a $`g`$-small set above a root where $`B`$ was $`g`$-small, provided no shorter prefix of that root was already forbidden. Throughout, take this closure only inside the present rooted tree from its stem onwards. Truncate a purported big witness at first crossings and graft the original $`B`$-witnesses there. Thus, after closure, $`B`$ is $`g`$-small above every surviving string. One pass suffices by the same grafting argument.
* If an already $`g`$-small upward set has no point comparable with a node $`\tau`$, adjoining an upward set lying above $`\tau`$ that is $`g`$-small there preserves the original $`g`$-smallness. Any new witnessing tree using a leaf in the added region would have a $`g`$-bushy subtree above $`\tau`$ wholly witnessed there. It is enough to check this rule at finite steps since witnesses are finite.

A condition consists of a stem $`\sigma`$, an above-stem $`W`$-c.e. tree $`S`$ where each nonterminal node enumerates its entire finite successor set at once, a forbidden upward subset $`B`$ of $`S`$ containing all terminal nodes, and $`W`$-computable thresholds $`p,g`$. The tree is $`p`$-bushy at nonterminals, $`B`$ is $`g`$-small above $`\sigma`$, and $`p>g\ge2`$ from the stem on, with $`p(t)/g(t)\to\infty`$. There is no effectiveness assumption on $`B`$. Apply the closure just described. The viable tree $`T=S\setminus B`$ then has successor cost at least $`p-g+1`$ at each node, hence is pruned. Extensions restrict to a viable longer or equal stem, shrink $`S`$, preserve all old prohibitions there and may add new ones; the thresholds may change. We may pass to arbitrarily deep viable stems to make eventual numerical inequalities hold. If $`B`$ was c.e. in a further oracle $`A\ge_T W`$, all the extension steps below preserve that property: closure recognizes finite witnesses and restriction uses c.e. tree intersection.

Fix one $`W`$-oracle binary output functional $`\Gamma`$ on $`\Omega`$, using monotone finite output evidence $`\Gamma^\tau`$ (consecutive defined binary values seen with bounded time and use). We deal with all such functionals successively. Set $`b=\lfloor\sqrt{pg}\rfloor`$ pointwise, trimming the stem so $`p>100b`$ and $`b>100g`$ on the tail. Both $`p/b`$ and $`b/g`$ tend to infinity.

If, for some viable $`\rho`$ and $`n`$, the set $`C_n=\{\tau\in S:|\Gamma^\tau|\ge n\}`$ is $`12b`$-small above $`\rho`$, move to $`\rho`$ and forbid $`C_n`$ in addition to $`B`$, with threshold $`13b`$. This forces partiality. Otherwise

```math
C_n\cap T\text{ is }11b\text{-big above every }
                      \rho\in T\quad\text{for every } n.           \tag{3}
```

Indeed $`C_n\setminus T\subseteq B`$ and $`g\le b`$.

## 3. The compact alternative and simultaneous splitting

For a nonempty finite set of binary reals $`Y`$ put

```math
D(Y)=\{\tau\in T:\Gamma^\tau\text{ is not an initial segment of any } y\in Y\}.
```

If $`D(Y)`$ is $`4b`$-small over a viable $`\rho`$, take $`m`$ distinguishing the members of $`Y`$ by their first $`m`$ bits. By (3) choose $`\nu\in C_m\cap T`$ extending $`\rho`$ such that $`D(Y)`$ is still $`4b`$-small above $`\nu`$; the roots witnessing bigness would themselves be $`4b`$-small above $`\rho`$ by grafting. Thus $`\Gamma^\nu`$ names one $`y\in Y`$. For each $`n\ge m`$, subtracting $`D(Y)`$ in (3) leaves a $`7b`$-big set above $`\nu`$ showing $`y\upharpoonright n`$. Compute this prefix using only $`W`$: search $`S`$ for a $`5b`$-bushy witness above $`\nu`$ displaying one common $`n`$-bit string. A wrong answer would have all leaves in $`B\cup D(Y)`$, which is $`5b`$-small there. Consequently $`y\le_T W`$, without assuming anything about the complexity of $`Y`$. Restrict to $`\nu`$ and forbid, in addition to $`B`$, every string in $`S`$ displaying disagreement with $`y`$, with threshold $`5b`$. This forces any total output to be computable in $`W`$; the new forbidden test is $`W`$-c.e. apart from the old $`B`$.

Suppose neither case occurs. For each fixed viable $`\rho`$ and fixed finite number $`M`$, for all sufficiently large $`n`$ and **every** $`J\subseteq 2^n`$ of size $`\le M`$,

```math
\{\tau\in C_n\cap T:\Gamma^\tau\upharpoonright n\notin J\}
                          \text{ is }4b\text{-big above }\rho.       \tag{4}
```

Otherwise choose unbounded failure lengths and pass to a subsequence, padding the lists to size $`M`$ by repetition and extending entries arbitrarily to reals. Empty lists cannot fail by (3). By compactness the ordered lists converge coordinatewise to a finite tuple with range $`Y`$. If a finite $`4b`$-bushy witness to $`D(Y)`$ exists above $`\rho`$, for all sufficiently large lengths in this subsequence its leaf outputs already disagree with every listed word. Use (3) at every leaf to prolong that witness to $`n`$ bits of convergence, contradicting the failure. Hence $`D(Y)`$ was small, a case already handled.

For each $`\rho,n`$ let $`\mathcal F`$ consist of the color sets $`V\subseteq 2^n`$ for which the $`n`$-bit preimage in $`C_n\cap T`$ is $`b`$-big above $`\rho`$. This is an increasing Boolean family. Under the fair random red/blue coloring of the output words its red set belongs to $`\mathcal F`$ with probability tending to **one** as $`n\to\infty`$, with $`\rho`$ fixed. Otherwise §1 supplies bounded-size deletions along an infinite subsequence. But (4) then says that every four-color partition of the undeleted words has a color in $`\mathcal F`$, by subadditivity of smallness. A uniform independent four-coloring makes each color marginal exactly the product law in (1), a contradiction by the union bound.

For any finite collection of viable stems, therefore, there is a single binary partition of an arbitrarily long output level with **both** colors $`b`$-big over **each** stem. No rate, independence across stems, nor bound on their number is required. Repeat on all leaves of the finitely many witness trees, choosing a later output level each time, and concatenate. After $`j`$ repetitions every prescribed binary pattern of $`j`$ colors has a $`b`$-bushy preimage over every original stem (later outputs retain earlier colors). Assign distinct patterns to the finitely many original stems and retain their respective finite $`b`$-bushy witnesses. We have thus obtained mutually incompatible output groups for the stems. The leaves can always be prolonged by at least one level in $`T`$ without reducing bushiness.

## 4. Effective delayed decoding

Here is the implementation, since the viable tree is not available to the decoder. Start the new tree $`S'`$ at $`\sigma`$ with all its immediate children in $`S`$; their finite antichain $`F`$ is the first front at pivot $`\sigma`$. In general the front $`F`$ at a pivot $`\pi`$ is the leaf set of an already inserted finite $`b`$-bushy tree above $`\pi`$, each leaf a proper extension. Independently at each such pivot, conduct a $`W`$-effective search for the following finite certificate.

* Choose a nonempty $`F'\subseteq F`$ with $`F\setminus F'`$ $`g`$-small above $`\pi`$.
* For each $`\tau\in F'`$ give a finite $`b`$-bushy subtree of $`S`$ above $`\tau`$, with leaves proper extensions. The output words on the leaves of one such tree must all be incompatible with every output word on leaves of any other such tree.

The smallness of a **finite front subset** is decidable by its finite prefix tree. All other tests are positive finite tests, and the search uses a fixed enumeration. If $`\pi\in T`$, the search terminates: take $`F'=F\cap T`$ for existence and apply §3. On success declare the discarded nodes $`F\setminus F'`$ terminal; insert the indicated finite trees all at once and use their leaf sets as the new fronts at their respective pivots $`\tau\in F'`$. In particular we do **not** require any progress at a pivot in $`B`$.

The resulting $`S'`$ is a $`W`$-c.e. tree of the same all-at-once type, $`b`$-bushy at nonterminals. Let $`D`$ be all discarded nodes, upward closed in $`S'`$. At the time a pivot acts, no earlier discard is comparable with it: the prior pivots on its branch retained that route, and all other actions were on disjoint branches. Thus the last smallness rule of §2 gives that $`D`$ is $`g`$-small at $`\sigma`$. Any terminal node of $`S'`$ is either a discard or at a stalled front whose pivot is in $`B`$, hence is itself in $`B`$. Forbid $`D\cup(B\cap S')`$ and close with threshold $`2g`$. Since $`b/(2g)\to\infty`$ this is a condition. The discarded nodes are enumerated with $`W`$.

For any surviving path $`G`$ with total output, given $`W\oplus\Gamma^G`$ and the fixed finite construction description, start at the original pivot. Run its search, then identify the unique retained front member whose group has an output word agreeing with the observed output. The true member has such a word; all rival groups are incompatible. This gives the next pivot, and iteration gives unbounded prefixes of $`G`$. No test of membership in $`B`$ or $`T`$ is involved.

We have proved for every condition and functional that an extension forces either partiality, output computable in $`W`$, or $`G\le_T W\oplus\Gamma^G`$. Choose a descending sequence handling all functionals, extending stems strictly, and also avoid every $`W`$-computable path: after trimming, viable successor cost is at least two and a singleton has cost at most one. The union $`G`$ is a surviving path for every earlier condition and $`\deg(W\oplus G)`$ is minimal over $`\deg W`$. This is an existence construction, not a uniform effective search for a condition deciding the cases.

## 5. Two instantiations

For the opening assertion take $`D_t=\{0,\ldots,h(t)-1\}`$, cardinality cost, full tree, $`p=h,\ g=2`$. Start after all low-width exceptions with a finite stem avoiding $`x`$. Forbid agreement with $`x`$ on any remaining coordinate. This is $`2`$-small: a finite $`2`$-bushy tree always has a root-to-leaf path avoiding one forbidden choice at each level. Take $`W=\varnothing`$. The same argument is valid over arbitrary $`W`$ for a $`W`$-computable width. The width need only tend to infinity, with no computable modulus.

For the second application let $`A`$ be **any** binary tape. Let $`m_W(n)`$ be the least $`s\ge n`$ by which the usual increasing enumeration of $`W'`$ agrees with $`W'`$ below $`n`$. Enumerate, in $`W`$-computable order, the events $`(n,s)`$ for $`n\ge2`$ consisting of $`s=n`$ and all subsequent stages at which the first $`n`$ bits change. Every row has at most $`n+1`$ events and its last event is $`(n,m_W(n))`$. The event number $`t`$ is our physical level; its $`n`$ tends to infinity. At that level let $`D_t`$ consist of all subsets $`S_0`$ of $`2^s`$ with at most $`n`$ elements. For $`L\subseteq D_t`$ put

```math
c_t(L)=\min\{|P|:P\subseteq 2^s,\ 
                    P\text{ is contained in no }S_0\in L\}.
```

This is well defined because $`2^s`$ has more than $`n`$ elements. The full alphabet has cost $`n+1`$; a singleton has cost one. Union subadditivity follows by taking the union of the two witnessing $`P`$'s. Use the full tree with $`p(t)=n+1,\ g=2`$. At each last event require that the set displayed by $`G(t)`$ contain the true string $`A\upharpoonright s`$. All violations together are $`2`$-small, by the same root-to-leaf argument: successors of cost at least two always allow inclusion of any one prescribed word. The construction need not recognize the last event.

Consequently a **single** $`U=W\oplus G`$ of minimal degree over $`W`$ enumerates uniformly in row $`n`$ a $`U`$-c.e. list of at most $`n(n+1)`$ strings containing $`A\upharpoonright m_W(n)`$: display each event's entire set. No row-completion signal is given. If $`A\oplus U`$ is array recursive over $`W`$, then $`A\oplus U`$ is c.e. traceable over $`U`$: for each total $`\Phi^{A\oplus U}`$ the true $`A`$-uses are eventually at most $`m_W(n)`$ by the array modulus criterion; try each candidate, abandoning any computation reading beyond it. There is one value per string at most, finite exceptions can be patched, and a single computable order serves all total functions. **This implication does not establish the additional array-recursion hypothesis.** In particular when $`A=W'`$ the join must fail it. A claimed unconditional collapse of the three-block compiler would need more than this application alone.

## Independent checks

The exact 17,889-byte review draft was checked independently: root passed the biased influence and deletion proof (§1), Guard passed the viable-tree and compact alternative argument (§§2–3), and Adversary passed the elementary rules, delayed decoding and both applications (§§2,4–5). The conditional array-recursion premise in §5 is not supplied by those checks.

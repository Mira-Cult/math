# A nonhigh source admits a minimal auxiliary with a hyperimmune-free join over the source

This strengthens [the delayed-slalom theorem](delayed-slalom.md), abbreviated DS, by replacing hyperimmune-freeness of the source by **nonhighness**, at the cost of changing the base of the hyperimmune-freeness conclusion. It combines DS's delayed choices with two devices: process a proposed finite schedule by least certified cost, and choose a subsequence of physical positions by a one-step lookback. These allow success on unboundedly many rounds rather than on every round. No non-DNC assumption is used.

**Theorem.** Suppose $`W\le_T A`$ and no total $`A`$-computable numerical function eventually dominates every total $`W`$-computable numerical function. Then there is $`U\ge_T W`$ such that:

1. $`\deg U`$ is minimal over $`\deg W`$, and $`U\nleq_T A`$.
2. Every total numerical function computed by $`A\oplus U`$ is bounded by a total $`A`$-computable one.
3. If, additionally, $`A`$ is array recursive over $`W`$, then $`A\oplus U`$ is c.e. traceable over $`U`$; in particular it admits a strong minimal cover in the cone above $`U`$.

The non-domination hypothesis is the usual nonhigh condition. In particular it holds if $`W''\nleq_T A'`$: a dominating function would make totality of $`W`$-programs limit-computable in $`A`$ by comparing initial convergence times with the function. No assumption $`A\le_T W'`$ is made.

## 1. The fixed apparatus and a positive envelope

Use the exact conditions, compression cost $`w`$, reserve and minimality refinements of DS §§1–2. Add to its raw sequence of positions one position of row $`n\ge16`$ at stage $`n`$ and one at each stage $`t>n`$ at which the usual increasing $`W`$-enumeration of $`W'`$ changes below $`n`$, with a fixed tie order. All positions at stage $`t`$ have word length $`t+16`$. The stream is still $`W`$-computable; each row is finite, the default position at each stage is retained, and a position for a computation of value $`v`$ has raw index and word length at least $`v`$. No change to DS's proof of minimality or the initial prohibition is needed. The latter requires every raw letter to display the corresponding true prefix of $`A`$ somewhere in its list.

Recall: a condition has a $`W`$-c.e. tree of finite raw words with all children of each nonterminal issued at once and an upward, closed $`A`$-c.e. forbidden set $`B`$ containing all terminals. A node outside $`B`$ is viable. At each nonterminal the old successor cost is subadditive, the old prohibition is $`g`$-small above each viable node, and successor cost at depth $`l`$ is at least $`p`$ even after arbitrary simultaneous prescriptions on the first halves of slots in all traversed positions of rows at most $`l`$. Depth counts **edges** from the old stem. Work on a tail where $`b=\lfloor\sqrt{pg}\rfloor`$ satisfies $`p>100b,\ b>100g`$, pointwise. Both ratios tend to infinity with raw length.

Fix a mixed numerical functional $`\Psi^{A\oplus G}`$, where $`G`$ is the raw path; $`W`$ is available from $`A`$. Let $`C_j`$ be the old nodes giving finite positive evidence of convergence at $`j`$. If any $`C_j`$ is $`12b`$-small above a viable node, the partiality refinement of DS §3 applies. Otherwise $`C_j`$ on viable nodes is $`11b`$-big above every viable node, for every $`j`$.

Above any old node of depth at least $`l`$, make the following positive search in $`A`$ for a finite old tree:

* its leaves have positive evidence of membership in $`B`$ or of convergence for **all** inputs $`0,\ldots,l`$;
* at each internal node successor cost is at least $`b`$ after every first-half prescription on rows at most $`l`$.

The one-node witness suffices at a forbidden node. For existence elsewhere, first go out through the last raw positions in the finitely many protected rows, using all viable successors. Then graft the big convergence witnesses successively for $`0,\ldots,l`$ at viable leaves. All tests of the finite structure use $`W`$ and the actual old tree; the leaf evidence also uses $`A`$.

Choose a strictly increasing total $`A`$-computable $`h(t)>t+1`$ bounding the following resources:

* raw lengths and old enumeration stages of all viable nodes of old depth at most $`t`$;
* at every old node of raw length and enumeration stage at most $`t`$, for every $`l\le t`$ not exceeding its depth, the cost of the preceding search. Here cost includes computation time, one past the greatest $`A`$-query, and the maximum raw length and old enumeration stage of any returned node.

The first bound is obtained by expanding the finite tree to depth $`t`$, waiting for each needed child list or evidence of $`B`$; branches stopped this way contain no viable descendants. The second is a finite batch of total positive searches. The $`W`$-oracle can be supplied separately throughout. This $`h`$ need **not** have a $`W`$-computable majorant.

## 2. A scheduling lemma with one-step lookback

Put $`H(r)=h^{\,r+2}(2r+4)`$, using iteration. By the hypothesis on $`A`$ choose an increasing $`W`$-computable function $`q`$ with

```math
q(r)>H(r)
```

for infinitely many $`r`$. We need late-enough physical positions, with both a small **row number** and a small **previous position** compared with the successful $`r`$. Merely spacing positions using $`q`$'s values need not bound actual program runtimes.

For index $`i`$, let $`N_i=\max(32,i)`$. Denote by $`k_i(n)`$ the raw index of the position issued for $`(n,i)`$ when it occurs. Consider the partial operation

```math
T_i(m)=\max\bigl(\{2m+32\}\cup
      \{k_i(j)+1:N_i\le j\le m\}\bigr),
```

waiting for all indicated positions. Use the parameterized recursion theorem for a $`W`$-program $`i`$ which on $`n\ge N_i`$ returns

```math
\Phi_i^W(n)=q(T_i(n-1)),
```

with harmless default on smaller inputs. This is total by induction: only positions issued for **strictly smaller arguments** of this same program are needed. Each such position can be found by scanning the fixed raw stream, which uses only bounded simulations at each finite stage. No unknown last-position test is involved.

Fix $`a_0\ge N_i`$ and $`a_{j+1}=T_i(a_j)`$. One parity of $`j`$ has infinitely many intervals $`(a_j,a_{j+1}]`$ containing a success $`r`$ for $`q`$; fix it. At new depth $`l`$ take $`j=2l+\epsilon`$ for this parity and use

```math
n=a_j+1,\qquad k=k_i(n),\qquad s=\text{word length at }k .
```

These are $`W`$-computable with fixed constants, regardless of the nonuniform choice of parity. We have $`n>l`$. The previous selected position, when there is one, is strictly below $`a_j`$, since $`a_{j-2}+1\le a_{j-1}`$ and $`a_j=T_i(a_{j-1})`$. On each successful interval,

```math
n\le r,\qquad \min(k,s)\ge q(a_{j+1})
                              \ge q(r)>h^{\,r+2}(2r+4).           \tag{1}
```


## 3. Trial edges, including failed rounds

We produce a $`W`$-c.e. tree of compressed edges above the current stem. At its node $`\tau`$ of new depth $`l`$ use the row and position above. If $`|\tau|>k`$, simply take one old edge with DS's compression cost and reserve, waiting for the old list. Otherwise work to the first old edge crossing $`k`$, meaning its child has raw length $`>k`$ for the first time. A crossing is called shallow when its old **parent** has depth less than $`n`$.

Put $`R=\lfloor n/2\rfloor`$. For every vector $`\alpha`$ of $`R`$ possible $`s`$-bit words, build a preliminary finite tree as follows. Start with the node $`\tau`$. A round tries each unused slot of $`\alpha`$ as the proposed $`A`$-prefix for the positive search at every current leaf, independently of the other slots. The cost of a slot is the maximum of the individual search costs over these leaves, not the time for processing all slots together. Admit only completed, structurally correct certificates with cost at most $`\min(k,s)`$; abandon an out-of-prefix query. Among admitted slots take one of **least** cost, graft all its trees, and remove that slot. If none is admitted stop. Stop also when all slots have been used. Wrong guesses can provide spurious leaf evidence but cannot change any of the checks of the true old structure or the first-half reserve. No preliminary edge reaches beyond $`k`$. The construction is finite and $`W`$-computable.

For each $`\alpha`$, search for a finite first-crossing front extending the preliminary tree in the following sense:

* each path to an endpoint passes through a preliminary leaf;
* every deep (not shallow) endpoint displays exactly $`\alpha`$ in the first $`R`$ slots at $`k`$;
* at every internal old node successor cost remains at least $`b/2`$ after all prescriptions on rows at most $`l`$.

These are finite positive tests. At a viable $`\tau`$ they succeed: keep viable children in the preliminary tree (loss less than $`g`$), and then expand through first crossing. At a parent with old depth at least $`n`$ prescribe the row $`n`$ vector in addition to all rows at most $`l`$; at a shallower parent use all viable children. These choices still leave the requisite cost by the old reserve, since the old depth is at least $`l`$ throughout. Here $`n>l`$, so the two prescriptions are disjoint. Crossing takes uniformly finitely many old edges because each increases raw length. Take the union over the finitely many $`\alpha`$; it is prefix-free since these are first crossings in the same old tree.

For any subset $`L`$ of that union and any $`P\subseteq 2^s`$, let $`L_P`$ include **all shallow** members of $`L`$, together with the deep members displaying all of $`P`$ among the first $`R`$ slots. Give the child list cost

```math
c^*(L)=\min_{P\subseteq 2^s}(|P|+w(L_P)).
```

Here $`w`$ is the DS compression cost with old $`g`$. Monotonicity, the singleton and empty-set bounds hold as before; subadditivity uses
$`(L\cup L')_{P\cup P'}\subseteq L_P\cup L'_{P'}`$, also for shallow members. Put

```math
Q_*=\min_{\rho\ \mathrm{internal}}\lfloor b_\rho/(2g_\rho)\rfloor,
 \qquad p^*=\min(R+1,Q_*),\qquad g^*=4.
```

After any new reserve prescription, if $`|P|\le R`$ a vector containing it has its full prescribed front available in $`L_P`$, of compressed cost at least $`Q_*`$. Larger $`P`$ already pay $`R+1`$. For a skipped position use $`w,Q_*,4`$ directly on the single old edge. The new ratio tends to infinity: old ratios do, and an unbounded sequence of raw lengths in a fixed finitely branching tree has unbounded depth tending to infinity, hence $`n\to\infty`$.

Inherit old $`B`$ and forbid each **deep** new edge missing $`A\upharpoonright s`$ in its first $`R`$ slots; impose no new requirement on a shallow or skipped edge. All these tests are $`A`$-c.e.; stalled searches occur only above old forbidden nodes. In any purported $`4`$-bushy witness, at each non-skipped fork take $`P=\{A\upharpoonright s\}`$. The retained children have $`w`$-cost at least three and never miss the required word on a deep edge. At a skipped fork use its full witness family. Expanding each fork and grafting gives an old $`g`$-bushy witness into $`B`$, impossible. Close this new small prohibition as in DS.

## 4. Why infinitely many rounds really work

A branch reaching new depth $`l`$ has old depth at most the previous largest selected raw position plus $`l+1`$, or zero at $`l=0`$. Indeed a non-skipped first crossing ends at old depth at most $`k+1`$, and a skip adds only one old edge. At a successful interval the previous selected positions are all below $`a_j`$ (they need not themselves be increasing), so the old depth is at most $`2r+4`$. For any viable $`\tau`$ there, its raw length and old enumeration stage are therefore bounded by $`h(2r+4)`$. In particular this round is not skipped. Nor can any viable crossing be shallow, since its viable child would have old depth at most $`n\le r`$ but raw length $`>k>h(r)`$.

Consider a vector containing the true prefix. Until a true slot is selected, after $`v`$ completed rounds the leaf lengths and enumeration stages are bounded by $`h^{v+1}(2r+4)`$. This is true initially. The true slot's search succeeds everywhere with cost at most $`h^{v+2}(2r+4)`$, within the cutoff by (1) since $`v<R\le r`$. The least-cost choice thus preserves the bound for the next round, even for a wrong slot. Consequently some true slot is selected, and every preliminary leaf then lies in $`B\cup\bigcap_{t\le l}C_t`$, a fact preserved by all later extensions. A deep endpoint identifies its vector uniquely. Since every surviving edge here is deep and carries the true slot, all surviving paths have actual convergence on $`0,\ldots,l`$ by that edge.

For each input $`t`$, search in $`A`$ for a finite bar of the new tree with full child lists at internal nodes and evidence of the new prohibition or of convergence on $`t`$ at each leaf. One exists by any successful $`l\ge t`$, stopping early at forbidden nodes. The maximum of the finitely many displayed outputs (include zero) is therefore a total $`A`$-computable bound covering all surviving paths. The search never needs to recognize which rounds succeed.

Interleave these refinements with DS §2 for all binary $`W`$-readers, length growth and avoidance of the countable $`A`$-computable paths. As in DS this gives (1)–(2) of the theorem. For (3) let $`m_W(n)`$ be the last stage on row $`n`$ of the added $`W'`$-positions. This is the standard array modulus, eventually bounding every total $`A`$-computable function under the array-recursiveness hypothesis. For a total function from $`A\oplus U`$, its use on the $`A`$-track is bounded by an $`A`$-computable function by (2), hence eventually by $`m_W(n)`$. Enumerate all words in the letters at the added positions of row $`n`$ using $`U`$. There are at most $`n(n+1)`$, one long enough and correct. Dovetail with the actual $`U`$ and each candidate, abandoning out-of-range queries, and patch finitely many initial exceptions. This is a $`U`$-c.e. trace of width $`(n+2)^2`$. The relative strong-cover conclusion is [Ishmukhametov as used in the earlier transfer, §4](minimal-auxiliary.md).

Thus a guard $`N(m,d)`$ from [the three-block compiler](../proof.md) with $`d`$ array recursive over $`m`$ is possible only if $`d`$ is high over $`m`$. This is a restriction on potential counterfeits, not an exclusion of the high case.

## Review and scope

Two independent readers passed §§1–4 of the 14,625-byte mathematical draft, including reserve and compression on skipped and shallow edges, the strictly smaller-input lookback, control of all previous positions, least-cost scheduling through false candidates and mixed hyperimmune-freeness with the added array-modulus positions. The coordinating reader also checked the scheduling and resource argument. This proof uses the cited DS and bounded-deletion constructions. It makes no conclusion about high sources or about whether separate strings of degree guards suffice to extend the singleton compiler.

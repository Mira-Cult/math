# Exact advice–work frontiers on Horn diamond chains

We determine the exact frontier for an explicitly scoped family and two fixed readers. Even when a sketch may name either arm of any diamond and choose arbitrary earlier contexts, its optimal restart frontier has a closed form. Persistent memoization gives a different frontier with the **same** source proofs. The statements count proof records exactly and relate those counts to paid bit costs. They are not lower bounds on Horn entailment, on every proof format, or on a reader allowed to compress its output.

## 1. Instance, sketch, and readers

Use propositional definite Horn clauses with one rule for each derived atom. For $n\ge1$ the input explicitly lists the fact $z_0$ and the rules
$$
\ell_i\leftarrow z_{i-1},\qquad
r_i\leftarrow z_{i-1},\qquad
z_i\leftarrow \ell_i,r_i
\quad(1\le i\le n).
$$
The goal is $z_n$. This is the dependency graph of a sequence of elementary branching-and-joining derivations. A repetition of the *same* atom when searching backward is a shared derivation opportunity, not a new logical assumption. The source table is given once; it is not an exponentially expanded proof. Its row order is fact, then the three displayed rules at each level. The immutable table and the input fact are always available.

A sketch lists distinct non-fact atoms from the table, with the target last. For each atom it either specifies all earlier listed atoms as its context, or supplies any list of distinct earlier atom names. Every named anchor must be proved; an unused anchor still needs a proof if it is in the sketch. There is no arbitrary formula, hidden lemma, or repetition-encoding operator in the sketch. Let $b=\lceil\log_2(3n+3)\rceil$ and $w=b+1$. Each record uses a $b$-bit atom ID and a one-bit context tag. "All earlier" needs no further data: its context is the persistent prefix of this charged declaration list. An explicit context uses $b$ bits per referenced atom plus a reserved zero sentinel. EOF ends the list. Thus bit budget $a$ permits at most $R=\lfloor a/w\rfloor$ records, including the target, and $R$ all-prefix records fit. Neither the names in an explicit context nor the shared declarations are free. Source clauses are indexed by fixed-width atom IDs, with a constant-size arity tag.

The **restart reader** for a local goal uses the named context and the input fact as leaves. Otherwise it looks up the goal's unique rule and independently completes the ordered premises by recursion, with no cache of unnamed derivations. It emits an atom token for every node, including a fact or context read, and checks the tree. A local proof from prior proved anchors is a valid Horn derivation with authorized lemma references. Sequential let bindings assemble the actual checked proof of $z_n$ without copying earlier blocks. The acyclic rule table ensures this reader terminates and is complete for derivations of these goals in each declared Horn context. Its operational restriction is the tree it emits **within** a block, not absence of sharing **between** blocks.

Call the number of emitted local tokens its *occurrence work*. Write $U$ for total occurrences and $H$ for the maximum local occurrences. Define $F^{\rm tree}(n,R,h)$ as the least $U$ among successful sketches with at most $R$ records and $H\le h$, or $+\infty$ if none. This uses normalized output units; §4 gives the bit-cost inequalities for the corresponding actual completion frontier. A second reader sharing one memo table is defined in §5.

## 2. The exact restart frontier

Let $f(d)=4\cdot2^d-3$. For integer $R,h\ge0$:
- If $h<3$, the frontier is infinite.
- If $h=3$, it is $7n$ for $R\ge3n$ and infinite otherwise.
- If $h=4$, it is $6n$ for $R\ge2n$ and infinite otherwise.
- For $h\ge5$, put $r=\min(n,R)$. If $r=0$, it is infinite. Otherwise write $n=rq+s$ with $0\le s<r$. Then
$$
F^{\rm tree}(n,R,h)=
\begin{cases}
(r-s)f(q)+s f(q+1),&h\ge f(\lceil n/r\rceil),\\
+\infty,&h<f(\lceil n/r\rceil).
\end{cases}
$$

In particular, a single target record has $4\cdot2^n-3$ occurrences; roughly $n/d$ appropriately placed anchors reduce the largest block to order $2^d$ and total work to order $(n/d)2^d$. Merely exhibiting these placements would not give the lower bound: the proof below handles arm anchors, arbitrary contexts and all placements jointly.

### Context dominance and the local recurrence

For fixed anchor names, using all earlier available anchors never increases occurrence work. Sorting the names by the underlying row order, then using all earlier names, cannot remove an earlier usable ancestor: any dependency path stays strictly below its goal and a nonancestor is never read. Thus for the optimum it suffices to consider these cheapest prefix-context sketches, with exactly one fixed-size record per named atom. Conversely every originally admitted sketch pays at least as many records and cannot have better occurrence work than this replacement.

Just before stage $i$, let $p$ be the cost of reading or expanding $z_{i-1}$ using the accumulated named context. Initially $p=1$. If $z_{i-1}$ is named, $p=1$; otherwise $p\ge3$. Each named arm at stage $i$ costs $p+1$ to prove. If $j\in\{0,1,2\}$ of them are named, the prospective cost of $z_i$ becomes
$$
v=1+j+(2-j)(p+1).
$$
If $z_i$ is a chosen anchor, add its cost $v$ and pass state $1$ to the next stage. Otherwise pass state $v$ without paying $v$ yet. Thus prospective states are copy costs, not extra charged local proofs.

### Eliminating arm anchors for a threshold of at least five

Suppose $h\ge5$. At stage $i$ with at least one named arm, remove the named arms as follows. Earlier work is unchanged except for the explicitly charged insertion below, and no later step can refer directly to a removed arm except within a derivation of $z_i$.

1. If $p\ge3$ and just one arm was named, insert $z_{i-1}$ at cost $p$, instead of the arm at cost $p+1$. The cost of an unanchored $z_i$ changes from $p+3$ to $5$. If $z_i$ was already named, that is also the change in its proof cost, and the downstream state is still $1$. If it was not, downstream costs can only decrease. The number of names is unchanged. Inserting $z_{i-1}$ uses the previously available atoms in its own dependency cone, even if a retained earlier arm at stage $i-1$ is used there.
2. If $p\ge3$ and both arms were named, use $z_{i-1}$ and $z_i$ instead. Their costs are $p$ and $5$, at most $2(p+1)$ in sum. If $z_i$ was already named, do not name it twice, and its old cost $3$ is also saved. The next state is $1$, at most the old state. There is no increase of the number of names.
3. If $p=1$, use $z_i$ instead of the arm or arms, retaining it once if it was already named. Its cost is $5$. If it was already named, the old stage cost was at least $6$. Otherwise, with one arm the present cost increases by $3$ and the old prospective copy cost falls from $4$ to $1$; with two arms the present cost increases by $1$ and the old copy cost falls from $3$ to $1$. Some later actually paid proof must read or expand $z_i$: here $i<n$, and the first named goal strictly after this stage needs $z_i$ before any still later anchor can intervene. The saving on this occurrence alone pays that increase. Other later costs cannot increase.

All new individual proof costs are at most $h$: $p$ was below a previously paid $p+1$, and $5\le h$. Each operation removes at least one arm, introduces no new arm, preserves the target and does not increase total work or advice. Restart at the new context for the next operation. This produces a backbone-only sketch dominating the original among sketches with maximum block size at most $h$.

### Optimizing the backbone and the two small thresholds

For successive backbone anchors separated by $d\ge1$ stages, the cost satisfies $f(0)=1$ and $f(d+1)=2f(d)+3$, giving the formula above. If two gap lengths differ by at least two, shifting one stage from the longer to the shorter reduces their total and cannot increase their maximum. Splitting any gap into two positive lengths strictly reduces total work: $f(a+b)>f(a)+f(b)$ for $a,b\ge1$. Thus where feasible, use $r$ blocks with lengths $q,q+1$. Their maximum is the least possible at that record budget. This proves the formula for $h\ge5$.

For $h\le4$, if a stage passes a prospective state greater than $3$ to a later stage then no later admissible first goal can be proved: the cheapest next arm costs $p+1\ge5$, and further unmarked levels only increase $p$. Therefore at every stage we must name both arms, or name an arm and the backbone with $p=1$ (this latter option needs $h=4$). Naming neither cannot work, since even at state $1$ the backbone costs $5$, and otherwise it leaves an impassable state. The target must be named.

For $h=3$, both arms must be named and need state $1$; the backbone must also be named at every stage to reset the state before the next stage, and it is required at the last stage. This costs $2+2+3=7$ at each of $n$ stages. For $h=4$, each stage needs at least two names. A stage with incoming state $1$ and one arm plus backbone costs $6$ and retains state $1$. Two arms with no backbone cost $4$ from state $1$, but move to state $3$. Every $1$-to-$3$ transition is matched by a later $3$-to-$1$ transition because the last backbone is named. A stage with incoming state $3$ costs at least $8$, paying the earlier saving, and a stage naming both arms and a backbone from state $1$ costs $7$. So the total is at least $6n$, attained by using one arm plus backbone every time. Below $h=3$ even the final goal and its two leaf references cannot be emitted. The argument covers $n=1$ without a special convention.

## 3. Constructing advice without a completed proof

Given $n,R,h$, the previous formula first decides whether any sketch can meet the occurrence thresholds. If $h=3$, write both arm names and the backbone at every stage; if $h=4$, write one arm and the backbone at every stage. For $h\ge5$, scan the source stages and write the backbone at the ends of $r-s$ blocks of length $q$ and $s$ of length $q+1$. These are all-prefix records. The producer reads no expanded proof, uses only the indices and chosen thresholds, and writes the full encoded advice. On the explicit indexed family it takes $O(nw)$ bit work plus the work of reading binary parameter encodings and a polynomial in the bit length of $n$ for the elementary arithmetic. For the threshold comparison, compute the bit length of $h+3$ to decide $4\cdot2^{\lceil n/r\rceil}\le h+3$, without running a proof search. Computing the optimum itself requires at most $O(n)$ output bits, and can use binary shifts and ordinary integer arithmetic. This is uniform in $n,R,h$.

## 4. Bit accounting and composition

Here is a bit implementation, not an assertion that every compiler has the same bit-level constants. Use a random-access bit-cost model: a word of $O(w)$ bits can be read, written, compared or indexed at cost $O(w)$, with the address charged. Output is append-only, charged by bytes/bits emitted; it need not be indexed by an address of the size of the whole expanded tree. The immutable source table, advice list, context masks and recursion stack have polynomially many words in $n$. Source preprocessing reads and indexes the displayed explicit table in $O(nw)$ bit work, without proving any non-fact atom.

For a local restart goal, append a fixed-width token containing its atom and a tag (rule, fact, or prior anchor). The parser/checker tracks the expected atom and pending premises on a stack of depth $O(n)$, checks the ordered rule row or verifies the permitted leaf, and marks the anchor as justified only after the block finishes. A prefix-context check reads a justified-name flag; an explicit context can be installed and cleared by scanning **its own encoded list** and charging those operations. Nothing requires scanning all previously produced proofs or copying a context. The producer and the checker can process the local tree as a stream. Checking does not reuse a subproof merely because a node with that goal was seen earlier in this block. To assemble the proof use a named Horn binding for each checked block, referring only to previously justified bindings. The final proof is those blocks, not their substitution into one large proof tree; one can check the concatenation by the same token/stack algorithm. If a specification requires unsharing even named bindings, that is a different observable and would restore the exponential final output.

Every emitted token uses at least $w$ bits, so each local bit count is at least $w$ times its occurrence count, regardless of the context syntax. With all-prefix advice there are absolute constants $K,K'$ such that each local completion and check takes at most $Kw$ times its occurrence count, and the total input read, proof construction/check, and assembly take at most $K'w(n+U)$ bit work. The same total upper bound with an added $O(|S|)$ charge holds for an explicit-context sketch $S$ (its local charges include its own explicit context list). Working storage for the displayed routines, excluding output, is $O(n^2w)$ bits even if every explicit context is stored rather than streamed. Uniform discovery can be charged separately by §3, or included in the same bound up to binary parameter input and elementary arithmetic. No machine word has to hold $U$ in this streaming execution.

In particular, let $F^{\rm bit}(n,a,t)$ count actual restart bit work including initial input and final checking/assembly, restricting the sketch bits to $a$ and each local bit work to $t$. Then for $R=\lfloor a/w\rfloor$,
$$
\begin{aligned}
F^{\rm bit}(n,a,t)
  &\ge w\,F^{\rm tree}(n,R,\lfloor t/w\rfloor),\\
F^{\rm bit}(n,a,Kwh)
  &\le K'w\bigl(n+F^{\rm tree}(n,R,h)\bigr).
\end{aligned}
$$
The lower bound includes the case of infeasibility. The upper bound chooses all-prefix advice. These are paid bit guarantees at explicit rescalings of the local threshold, not exact instruction counts in an implementation. The equalities in §2 concern the specified units. Working memory, total work and the maximum gap are not parallel span.

## 5. Shared completion: a different exact normalized frontier

Keep the same source and sketch format. The **shared reader** carries one table of already checked proof nodes across every request. A cache entry for an atom is a checked derivation from the original source (via other earlier checked entries), not an assumption that an unproved supplied anchor holds. A request runs the same backward lookup, but stops on any already checked atom and writes at most one new postorder rule record for each newly checked atom. These records cite earlier IDs. This is a global proof DAG with all premises justified. There is no hidden proving in source preprocessing, and no eager search for atoms outside the actual backward requests. Narrow explicit context lists do not falsify memo entries: every cached proof is justified by the common source, independently of the choice to name it in the sketch. In the normalized memo count the input fact $z_0$ is initial; a new rule record, with all of its boundedly many references, counts as one. Existing-entry lookups still cost bits.

In any successful run, the target depends on **every** non-fact atom. Each emits exactly one rule record, so the total is $3n$ new records no matter how advice is chosen. Write $h$ for a cap on new records per request and $R$ for the advice record cap. Define the following $B_h(R)$ for $R\ge0$:
$$
\begin{array}{ll}
B_0(R)=0,\\
B_1(R)=\lfloor R/3\rfloor,\\
B_{3q}(R)=B_{3q+1}(R)=Rq & (q\ge1),\\
B_{3q+2}(R)=\lfloor R/2\rfloor(2q+1)+(R\bmod2)q & (q\ge0).
\end{array}
$$
The memo frontier is exactly $3n$ if $n\le B_h(R)$ and infinite otherwise. In particular if $R=1$, its largest gap is $3n$, as opposed to the restart $4\cdot2^n-3$; with several records, the leading scale of its largest gap is $n/R$ until it is bounded. The exponential gap at fixed advice is reproducible without probing any unproved anchor.

To prove the formula, the table after a request is a prefix of completed levels followed by possibly one or both arms of the first uncompleted level. This holds at the start and is preserved because reaching any atom at level $i$ requires every atom of levels below $i$. Its size $m$ gives this state up to the identity of a lone arm. Asking for an already checked atom costs zero additional proof nodes and need not be done. Among advancing requests, one can go to any $m'>m$ with $m'\not\equiv2\bmod3$, using the relevant first arm or backbone. State $m'\equiv2\bmod3$ can be reached only from $m'-1$, by asking for the missing arm: no other one request first reaches both arms without their backbone. Each change costs exactly $m'-m$.

On the infinite sequence of levels, taking the largest legal next $m'$ within $h$ dominates every other strategy. Indeed, from any larger state one can still attain every *larger* target that was reachable from a smaller state: non-$2$ targets cost no more, and a $2$ target already needed its immediate predecessor. Targets at or below the larger current state do not improve it. This proves the dominance inductively. To arrive at the finite target $3n$, replace the first jump past it by the jump to $3n$, which is legal and no more expensive. For $h=1$ the largest advance is one every time. For $h=3q$, the largest advance stays on backbones; for $h=3q+1$ with $q\ge1$, it first adds $3q+1$ and then adds $3q$ each time, retaining residue one. For $h=3q+2$, a pair of requests advances $3q+1$ and then $3q+2$ from each backbone; an odd last request adds $3q+1$. Taking the largest backbone attained under these upper endpoints yields the stated $B_h(R)$. The emitted advice can be computed by the same index scan, before running the reader.

Every fresh record uses a bounded number of lookups and references, and each request has one seed lookup. Computing a local batch emitting $m$ fresh rows and checking those rows costs $O(w(m+1))$ bits with all-prefix advice. Storing the cache, table, DFS stack and graph witness takes $O(nw)$ bits. Overall bit work with the optimal advice is $\Theta(nw)$, including input and final proof, and bit gap differs from the normalized new-record gap by the constant per-token scale $O(w)$ plus the per-request overhead. Computing the entire graph before the first requested proof would not be a free step in this comparison.

## 6. Robustness under transparent local proof refinements

There is a useful nontrivial class of syntactic changes for which the normalized advice trade-off survives. Keep $z_0$ fixed. Replace each old rule by an acyclic Horn **tree of fresh rule occurrences** with the old conclusion at its root. Its leaves have precisely one port for each old premise, and optionally extra fresh facts. Each distinct internal node proves its own fresh atom by the indicated children; a port is an actual read of that old premise. The block has at least one fresh rule node and at most $L$ total new rule/fact nodes (ports are not counted). Only its old conclusion is used from outside. The refined completion task may nevertheless name **any** helper atom as an anchor. Word width for its direct encoding is $O(\log(nL+2))$. This model allows, for example, separate joins of a premise with a fresh source fact followed by the original binary join, with an anchor at any intermediate result.

For $F^{\rm ref}$ with the same normalized restart convention, uniformly over such choices of the refinement,
$$
F^{\rm tree}(n,R,h)
 \ \le\ F^{\rm ref}(R,h),\qquad
F^{\rm ref}(R,Lh)
 \ \le\ L F^{\rm tree}(n,R,h).
$$
The same record cap $R$ is used on both sides, so under fixed $L$ the bit advice changes by at most a constant factor (use the appropriate declared atom width). The paid bit translations of §4 hold for the expanded explicit table with $O(nL)$ rows.

For the upper bound lift old names to their block roots. Each expanded old rule node is replaced by at most $L$ new rule/fact nodes in its local tree. There is one occurrence of each premise port: substituting the corresponding expanded subtree at that port does not duplicate it. Named leaves remain single reads. This gives the work and hardest-gap inequalities for that lifted sketch.

For the lower bound, a helper has a *support*, the set of old premise ports below it in its block tree. Ignore empty-support helpers; they carry no outside dependency. A helper with full nonempty support projects to the original conclusion of its block. A proper nonempty support contains just one port, since the old arity is at most two, and projects to that old premise. Old roots have full support. A proof occurrence of a supported atom can be projected without growing its tree:
- A named leaf projects to one named leaf. A singleton partial-support proof that is expanded follows the only supported branch until it meets a named leaf or the old premise; discard the support-free branches.
- For full support follow the chain of full-support nodes, stopping at a named leaf if encountered. Otherwise, for a binary old rule reach the first split into two supported children. Emit one old rule at that split and project the two singleton-premise proofs (and discard extra fact branches). For a unary rule the chain reaches the premise port without a split; emit its one old rule there and project the premise. The premise port is then handled in its own source block.
- The input fact can always be used directly.

Each old emitted rule, context leaf or fact has a different refined occurrence paying for it: at full support use the split or last unary node, then use disjoint child subtrees. Each projected named leaf comes from an earlier refined anchor. For each distinct projected name other than the input fact, take only the **earliest** refined anchor projecting there; to get the old target, use that same choice for its name if a helper preempts the root. The projected proof of the earliest anchor cannot read a prior anchor projecting to itself. Every other read in its projected proof is from a proper old ancestor, so the projected sketch can be sorted in old row order. Unneeded projected names may be discarded. All-prefix old contexts and the deterministic restart reader can only shorten a projected proof, since the old rule is unique. We have selected at most one local proof per retained name, hence neither total work, hardest gap nor name count increased. Helper support tables and first projected names can be computed by scanning the bounded local trees; this projection of advice needs no expanded-proof oracle. The existence proof used projected derivations to certify the screen just described.

This robustness does not cover shared edges **within the expansion of one rule** that use a premise many times, additional cross-block implications, summaries naming several unrelated conclusions, cache eviction policies, or arbitrary propositional cuts. In particular the shared reader of §5 really changes the computation rather than just recoding rule occurrences. No arbitrary polynomial simulation of proof systems is asserted.

## 7. Relation to prior work and remaining scope

Polynomial-time Horn entailment, proof trees versus proof DAGs, and tabling are standard. The exact result is instead the optimization over *all* permitted named sketches, including a lower bound after arbitrary intermediate names in the declared encodings, and an explicit maximum-local-cost axis. The analysis neither rules out a short proof of the goal nor forces a slow Horn solver: the shared reader supplies one. For background on proof-system encodings, see [Cook and Reckhow, *The Relative Efficiency of Propositional Proof Systems*](https://www.cs.utoronto.ca/~sacook/homepage/cook_reckhow.pdf). No conceptual or priority claim covers all proof sketches or even every acyclic Horn DAG.

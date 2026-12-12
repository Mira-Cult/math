# A single fresh BM4 copy suffices with a three-column seed

Use the exact Goucher expansion, the [X/R ancestor-chain formula](../fixed-copy-bm4-alternative/z2-bm4-xr-proof.md) and the finite [peel and greedy lemmas](../fixed-copy-bm4-alternative/z2-bm4-xr-cap2.md). Let S_h be the usual two columns of h zeros and h ones. Let D_{k,h} be k columns, column i consisting of h copies of i.

**Theorem.** Every finite or infinite cap-2 path from S_h can be simulated by a cap-1 path starting at D_{3,h+1}. After two initial [1] moves, each simulated move costs at least one [0] or [1]. A finite run ending at empty is simulated through empty. Consequently termination of **fixed index 1** from D_{3,h+1} implies termination of fixed index 2 from S_h, and the former primary move count is at least the latter plus two. This is a comparison of greedy runtimes, not a claim that their transcripts coincide.

The three-column seed must actually be written. In the X/R encoding, at H=h+1 its word is

    ##X R^H #X R^H X

with spaces omitted. There are two real unary runs. No twins, hidden marks or comparison scheduler need be stored by the fixed-index machine. **Using the unmodified seed fails**: fixed [1] on S_h takes exactly h+2 moves, since at h>0 the next chart is S_{h−1}, and S₀ then takes two deletions.

## 1. The marked-chain invariant

Fix a visible height h, bounding the virtual chart throughout. Pad omitted rows with zeros. In a physical chart X assign to each virtual column i a **primary** a_i and a **twin** a_i+1. These ordered pairs are disjoint, a₀=0, and if nonempty the final twin is the last physical column. Extra physical columns between successive pairs are allowed and are called hidden. Require:

* Every twin has its corresponding primary as immediate parent on each visible row r<h.
* The strict r-ancestor chain of each a_i, restricted to primaries and relabelled by their virtual indices, is exactly the virtual r-chain of i.

We use no numerical projection of entries. In particular the chain may run through hidden vertices and twins. Extra physical rows above the visible height are unrestricted. The empty chart corresponds to empty. The invariant implies matching visible projected ancestor tests, not equality of raw widths.

On D_{4,h} take primaries 0 and 2. All r-chains are simply the decreasing earlier indices, so this simulates S_h. In fact start at D_{3,h+1}. Its highest row h is 0,1,2; after [1] that row is 0,1,1 while rows below are unchanged. Another [1] pivots on column 0, giving top row 0,1,0,1 and lower rows 0,1,2,3, precisely the required four-column lift with one extra row. Both are honest expansions. The starting D_{3,h+1} is itself S_{h+2}[2], so it is an actual generated BM4 chart.

For independent tests one may lift *any* rectangular chart A by replacing each value v in column i with 2v, 2v+1 in its two adjacent physical columns, and using a_i=2i. Filtering a chain through earlier complete pairs by strict minima retains both members of a pair or neither when starting at an even value; the twin first sees the corresponding primary. Induction over the rows, starting from the unrestricted earlier list, gives the invariant.

## 2. One macro

Let L be the virtual final column. For reply 0, or if it has no parent, use [0] deletions to remove the last pair and any hidden positions after the preceding pair; when L=0 delete to empty. Prefixes do not change. Suppose instead the maximal virtual parent row is m with parent p, and the reply is 1 or 2. Write

    P=a_p,   T=a_L+1,   g=T−P≥3.

A **peel** at actual highest row k with last index Y and parent u means [1] followed by Y−u−1 trims [0]. By the peel lemma this keeps the old prefix and all last-column rows below k while moving the k-link back a step. To **expose** a strict m-ancestor v, peel until highest occupied row m has immediate parent v. The finite lexicographic proof there applies through every physical row, including any extra hidden height.

Since T is the twin of a_L, its m-chain goes through a_L and then P. Expose m with target P, then use [1]. This adds a translated copy of the block [P,T), starting at T. Stop tracking a_L as a primary: it remains physically present as a hidden bridge. Retain all earlier virtual pairs and add the pairs translated by g for i=p,…,L−1. At the end of the new block there is a spare final position

    T′=a_L+g=T+g−1,

the copy of the old bridge. For virtual reply 1, delete by [0] through all positions after the final chosen twin and finish.

For virtual reply 2 the m-chain at T′ reaches T, because the old m-chain of a_L reached P and the own-copy part is translated unchanged. Expose m there with target T, then use [1] again. The second physical gap is **g−1**, not g. It copies the interval [T,T′), thus every tracked pair of the preceding block but not the spare bridge. Add the pairs translated by 2g−1 from their original positions for i=p,…,L−1. Again trim all positions after the last chosen twin. Every copied pair stays together, and each twin link is internal to the copied interval, hence is preserved.

## 3. Verification of all projected chains

Fix a visible row r. Split the old virtual r-chain of each i∈[p,L] as U_i followed by V_i, with U_i in [p,L) and V_i in [0,p). Denote the relabelling of a block list into virtual copy q by a superscript q. Set

    χ_i :  r<m and (i=p or p occurs in the old r-chain of i).

By the ancestor-chain formula, the desired projected list for a new copy of i∈[p,L) is

    copy 1:   U_i¹,   [U_L⁰],          V_i
    copy 2:   U_i²,   [U_L¹, U_L⁰],    V_i,

where brackets are included exactly for χ_i. The retained copy 0 and earlier columns are fixed.

For the first physical copy, the projection of its own-copy part is U_i¹. Membership of P in a physical primary chain is exactly membership of p in the projected chain. Thus the physical bracket condition is χ_i. When it holds, r<m and the old lower chain of T survived all peels. This chain starts with the now-hidden a_L followed by its ancestors. Restricting to [P,T) and projecting therefore gives U_L⁰, not a spurious extra occurrence of L. The physical prefix before P projects to V_i. This proves the first displayed list.

For the second copy, the own-copy portion projects to U_i². Within the preceding block, T is reached from its primary corresponding to i exactly when p was reached in U_i, with i=p handled as the first position. Thus the bracket condition is again χ_i. If included, it takes the lower chain of T′ in [T,T′), which was not disturbed by exposure on m. Its own-copy section comes from the old chain of a_L in [P,T), so projects to U_L¹. Finally the prefix strictly before T is inherited from the first-copy list just proved: its projection is [U_L⁰], V_i with the same χ_i. Concatenating gives exactly the second displayed list.

There is no hidden assumption that translated link lengths are uniform across the two copies. The argument uses only order of tracked columns and actual strict chains. It covers m=0, p=0, adjacent p,L, arbitrary saved gaps between pairs, and zero-row trimming. This reestablishes the invariant and proves the path simulation by concatenation.

## 4. Consequences and limits

The physical greedy [1] run, **if terminating**, visits the endpoint of every shorter allowed choice [0] by prefix waiting, since a step deletes at most one final column and leaves all earlier entries untouched (in padded form). The greedy lemma therefore bounds any simulated play length, proving the stated comparison. The finite constructions and inequalities need no unbounded-descent principle.

Conversely, termination of all generated BM4 paths in a supporting metatheory is enough for external truth. In a comparison using the separate cap-3-to-cap-2 result, D_{3,2h+1} suffices for a virtual cap-3 path from S_h. Thus a proof of totality for the three-column fixed-1 schedule over all positive heights transfers to totality of that cap-3 schedule. An eventual stage fit of any virtual heights O(log(n+1)) survives doubling and adding 1. This does not by itself prove a cap-3 calibration or any claimed state count.

## 5. Independent numerical replay

[Macro](z2-bm4-xr-cap1.cjs) · [runner](run-z2-bm4-xr-cap1.cjs) · [numeric Goucher primitives](z2-bm4-xr.cjs). Every physical step uses the numeric expansion, not the serial rewrite or a forecast from parent arrays. The verifier compares projected whole chains and every adjacent twin at each boundary, including on non-redoubled paths with hidden positions.

The deterministic suite checks 38,433 virtual moves costing 293,679 physical primitive moves inside the macros. It includes 12,751 virtual index-2 moves, 4,277 of them positive cuts at m=0; 1,234 incoming boundaries with saved hidden positions; 360 mixed paths, including 60 from the three-column bootstrap; and 41,062 peels for which [1] alone would have left excess width. The longest observed macro used 8,352 moves. Bootstrap is separately checked at h=0 through 12 and the unmodified-seed negative at h=0 through 20. These are finite checks only, not a proof of an unbounded run or a tape implementation.
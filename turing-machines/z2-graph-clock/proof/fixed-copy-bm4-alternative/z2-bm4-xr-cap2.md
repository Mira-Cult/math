# Two fresh copies suffice to emulate three

The expander below is the actual normalized Goucher BM4 operation at the pins in [the X/R proof](z2-bm4-xr-proof.md). A move of index d writes d additional copies beyond retained copy 0. The physical alphabet of **replies** is {0,1,2}. No extra choices are added to the machine; the simulation is a mathematical comparison of plays.

**Theorem.** Every finite or infinite path from seed S_h with replies in {0,1,2,3} lifts to a path from S_{2h} with replies in {0,1,2}. Every virtual move costs at least one physical move. At completed virtual moves the widths agree, and all padded odd-row entries **and their immediate parents** recover the virtual chart. Empty is respected in both directions at those boundaries. Consequently, if fixed-index-2 greedy from height 2h terminates then fixed-index-3 greedy from h terminates and its move count is no greater.

This is an operational transfer, not by itself Z₂ calibration. In particular the runtime machine only needs index 2. The control choices, trims, and doubled height are on the comparison side.

## 1. Invariant and peeling

Pad deleted rows by zeros and their parents by absence, written −1. At a macro boundary virtual A and physical X have the same width, and for every virtual row j and column i

    X[i,2j+1] = A[i,j],     P^X_{2j+1}(i) = P^A_j(i).       (I)

Even rows are reserves. We never infer the second equality from the first. At a seed each present row has only the second-to-first link, so (I) holds. More generally one can initialize by repeating every row of a rectangle twice. A second strict-minimum filter at the same values leaves a strictly decreasing ancestor list unchanged, so both copies have the original parents.

At nonempty width L+1, suppose the highest occupied parent row of the final column is k with parent u. Define one **peel** to be [1] followed by L−u−1 moves [0]. This keeps the prefix before L, retains just the first new column at L, and restores width L+1. The trims are necessary if L−u>1. The numeric rule and the [parent law](z2-bm4-xr-proof.md) give:

* All values and parents below k at L are preserved: the added difference at the first fresh column restores its old value, and its old parent is in the retained block.
* The new row-k parent at L is the old row-k parent at u, strictly below u or absent. Higher rows can change freely.

Indeed [0] always deletes exactly the last column, and normalized zero-row clipping cannot change surviving values or parents in padded notation.

**Exposure.** Suppose t is a strict r-ancestor of L. By peeling one can reach a chart whose highest occupied row at L is r and whose immediate r-parent there is t, with all lower values/parents and the prefix unchanged. Until then the current highest k is at least r. If k>r a peel preserves the r-link; if k=r but its immediate parent exceeds t, a peel moves one step along the r-chain, which still reaches t. Across peels the tuple of parents at L from row r upwards, in **increasing row order**, decreases lexicographically. Its length is bounded by the initial padded height, each digit ranges from −1 to L−1, and it decreases at k after keeping all earlier entries. For example (L+1)^{height−r} bounds the number of peels. No well-ordering of arbitrary BM4 is needed here. When t already was the immediate r-parent, no peel at k=r occurs during exposure, so the row-r value is also preserved.

## 2. Lift each move

An empty chart has no move. For nonempty A, write L for the final index. If the virtual reply is 0 or the final virtual column has no parent, use physical [0]. Both delete exactly the last column even if a hidden even-row parent exists. This includes a chart of width one.

Otherwise let m be the highest virtual parent row, p=P^A_m(L), b=L−p≥1, s=2m+1 and r=s−1=2m. Expose s with target p. This only peels above s; all principal rows ≤s survive. An upper principal value at L might change. That does not matter: the virtual rule drops L and reads it numerically only **below** m. The copied block [p,L) is untouched. By (I) on principal rows below s, its climbing tests and differences match the virtual ones exactly. The parent law transfers every principal parent at the new boundaries: the first-column lower links come from the old final links, all others from the old block. Thus for virtual index 1 or 2 issue that index and finish. For index 3 issue [2] as a first step; at this point (I) matches the virtual index-2 successor.

Write B_q for the q-th copy of [p,L), beginning at p_q=p+qb, q=0,1,2. Trim by b−1 physical [0] moves to retain B₀, B₁ and only the first column p₂ of B₂, as well as the good prefix before p. In the exposed original physical chart, p was an s-parent of L, hence an r-ancestor of L. In the index-2 successor, the first column p₂ has the corresponding r-link into B₁ and its chain reaches p₁. This follows directly from (1) of the X/R proof, since r<s. Trims have not changed the chain.

Expose r at p₂ with target p₁. This may require both higher-row peels and genuine r-chain advancement. All principal rows below r and the entire B₁ survive. Issue [2] at the resulting gap b. Its retained block is B₁; the output has exactly two more blocks, in the places of B₂ and B₃. It remains to verify (I) against the virtual **index-3** successor, not merely its width.

* For j≥m the principal row 2j+1 lies above r. The last [2] copies the B₁ values there unchanged; B₁ itself has the old B values at these rows. Its principal parents are internal translations of old B parents, or fixed in the good prefix before p, or absent. This includes its first column, which at these rows inherited the old p parents. Relocating B₁ again therefore gives exactly the intended B₂ and B₃ parent maps.
* For j<m the principal row lies below r. Write Δ=A[L,j]−A[p,j]>0. Its current values at p₁,p₂ are respectively A[p,j]+Δ and A[p,j]+2Δ, unchanged by the last exposure, so the increment for the new copy is precisely Δ. The internal ancestry test inside B₁ is the same as in B: within-block parents translate, and a link leaving the block cannot return to it. Thus at a climbing site the B₁ value already shifted by Δ acquires one or two more increments, and nonclimbing sites stay at the old value. For nonfirst columns the principal parents inside B₁ are translations or old good-prefix links or absent, and relocate accordingly. For first columns the current p₂ parent is P^A_j(L)+b in B₁. Hence the two new first-column parents are P^A_j(L)+b and P^A_j(L)+2b, exactly as required.

This proves (I) afresh, regardless of the reserve parents left by the macro. It includes m=0 (no lower principal rows; r is row 0), b=1 (no trimming after the first [2]), and p=0. Padded comparison recovers the normalized virtual output by deleting all-zero final rows after reading the odd values. In particular hidden active even rows do not require any spurious virtual coordinates or new stage.

## 3. Paths and greedy comparison

Concatenate these finite positive-cost macros. No trim takes place on an empty chart. In a finite completed path the final chart is empty exactly if the virtual chart is empty, since widths agree at every boundary. An infinite virtual path yields an infinite physical one because each move contributes positive cost and exposure has a finite bound.

If fixed-2 greedy terminates, it dominates every capped path from the same seed. For each index a≤2 the padded successor at a is a prefix of the one at 2. Subsequent moves always preserve the prefix before the last column and decrease width by at most one. A terminating greedy continuation must first descend through the shorter width, at which point its normalized chart is exactly the index-a successor. This remains true at equal widths and no-parent moves. Iterating this argument along a path charges at least one distinct greedy move per capped move. Taking the virtual path to be fixed-3 greedy proves the theorem.

For stages n using input height n+2, this gives the comparison with physical stage 2n+2, not an uncharged same-height simulation. If a later diagonal requires fitting a virtual height H(n)=O(log(n+1)) inside stage n, the doubled height also fits eventually. Under terminating greedy the smaller seed occurs by first-width crossing: the first two columns after the first move from S_k are exactly S_{k−1} in padded notation for k>0. Thus under the explicit hypothesis of a calibrated cap-3 schedule, cap-2 totality would imply cap-3 totality by bounded finite manipulations; this lemma does not itself supply that calibration.

## 4. Finite audit and failure of coordinate-only projection

[Macro](z2-bm4-xr-cap2.cjs) · [runner](run-z2-bm4-xr-cap2.cjs) · [numeric primitives](z2-bm4-xr.cjs). The macro expands the **numeric** Goucher chart after each primitive reply, and tests the padded principal values and parent map at every boundary. It never uses the X/R word copier to predict the answer. The test suite includes all replies on small doubled rectangles and 420 mixed paths, keeping the actual reserve rows between moves.

52,368 virtual moves (12,798 at index 3) used 133,975 physical moves. There were 4,319 index-3 cuts at m=0, 1,136 at p=0, 3,863 at b=1, 2,647 at b>1; 316 one-column inputs; 3,125 incoming boundaries with nonduplicated reserve data. The run includes 2,280 initial exposure peels, 5,890 higher peels during reserve exposure and 252 genuine r-chain advances. 8,049 peels needed trims. A longest observed single macro used 5,913 physical moves. These checks test the operational construction, not its universal proof.

As a negative control, starting at S₄ with replies 1,2,1,1,1,1,1 gives a genuine cap-2 board whose odd-row values alone are misleading. At column 3 its physical row-1 parent is 0, whereas the array obtained merely by taking the odd rows has row-0 parent 2. The boundary test must and does reject it.
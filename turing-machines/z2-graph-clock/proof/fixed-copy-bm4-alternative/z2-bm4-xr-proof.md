# A three-letter BM4 word: one splice and one uniform cyclic copy

This is a complete source rewrite for **every fixed positive expansion index**, in particular 3 and 4. It applies equally if the supplied index varies. It uses three nonblank letters; implementation markers, states and motion are separate. No proof of Z₂ calibration follows merely from this codec.

Reference: Goucher’s [Reference.lean](https://github.com/apgoucher/z2_eq_bm4/blob/9bd7bb00bf9f6f191be45704c38b9f019278765c/Z2BM4/Source/Foundation/BMS/Reference.lean), Git blob 00ffe317d34b3a6dd84a012b323ec3c70bd2ce5f (also identical at fd800eccc0d345f9d23dddbe86781d92c0de86b0). Use zero-based columns and rows as in the reference. The parent-only quotient was studied earlier in an earlier forest-clock calculation (not needed below); below is a self-contained proof using the numeric rule.

## 1. The word

Column i is a delimiter # followed by exactly i copies of X, with letters R interleaved. For each row r having an immediate parent P_r(i), put one R **after** the (i−P_r(i))-th X, before the next X. Read the R's in increasing row order. This works because parent rows form an initial segment and their indices are nonincreasing: at the next row all eligible parents already lie on the preceding ancestor chain. In particular a missing parent is not an additional R. Keep **every** X, even after the last R.

The empty word means zero columns. # means one root column, not zero columns. The seed at height h is ##X followed by h copies of R. A numeric trim of all-zero final rows affects no parent and hence no encoded letter. The word forgets the original entries and is not injective on raw matrices.

### One move at index d

0. On empty input report stage termination; do not count an additional move. For d=0 or if the last column L has no R, delete its entire record, including its own #, and end this move. Otherwise:
1. Erase the X's **after** the final R of L; then erase that last R alone. The surviving payload has b copies of X and m copies of R. There is at least one X, so 1≤b≤L. Let p=L−b: walk back exactly b column delimiters from the start delimiter of L.
2. Append to the surviving payload of L the payload of column p, omitting just its first m R's (all its R's if fewer). Retain **all** its X's and do not copy its delimiter. This completes the new column L. Keep all earlier columns untouched.
3. With anchor a=p, take sources a+1,…,a+b in order. From the j-th of these, append one new # and the whole source payload, inserting b X's **immediately before** its (j+1)-st X, or at the end if that X is absent. Equivalently copy through X number j **including all R's attached to it**, insert b X's, then copy the rest verbatim. Advance a by b, so the next batch uses the newly emitted records. Perform d such batches, **omitting only the final source j=b of the final batch**. In total append d·b−1 records; there is no requirement to multiply these counters on tape.

Thus the retained copy is indexed 0; d=3 means three additional copies. For b=d=1 the splice alone suffices. There is no b=0 copy case. The approach spends tape on triangular X padding to avoid arithmetic on separate parent addresses, suffix inequalities, or a differently wired first-column emitter for every repetition.

## 2. Why the numeric expansion has a parent-only rule

Write A for the old numeric rectangle and L for its last index. Add formal level −1 whose chain at i is all earlier indices in decreasing order. Let D_r(i) be the list of strict r-ancestors of i, starting with the immediate parent; use the formal list for r=−1. To obtain D_r(i) from D_{r−1}(i), begin at value A[i,r], scan the list, and retain each **strict new minimum**, replacing the current value by it. Indeed the first is the greatest eligible smaller predecessor, and its lower chain is exactly the remaining tail, so the test iterates. This also proves nesting. Padding by zero rows is harmless.

Assume now there is a maximal parent row m, p=P_m(L), b=L−p. The block B=[p,L) has copies C_q(i)=i+qb for 0≤q≤d, retaining G=[0,p) before them. By nesting, p occurs on D_r(L) for −1≤r≤m. For r<m, the numeric expansion adds q·Δ_r, Δ_r=A[L,r]−A[p,r]>0, to entries C_q(i) with i=p or p on D_r(i); elsewhere it leaves the old value unchanged. For r≥m there is no addition.

Split D_r(i)=U_r(i) followed by V_r(i), according to membership in B and G, for i in B or i=L. Set T_r=U_r(L). For every i∈B the new ancestor list at C_q(i) is

    C_q(U_r(i)),   [C_{q−1}(T_r), …, C_0(T_r)],   V_r(i).        (1)

The bracketed part occurs **only if** r<m and (i=p or p occurs on D_r(i)). It is empty for q=0. Here C_q on a list applies the index translation elementwise.

Proof by induction on r. The formula at −1 lists all prior indices, in order. Suppose it is true at r−1 and apply the strict-minimum filter at r.

* For r>m no bracketed part is present at the preceding level, and all values are unchanged, so the filter does not change except for the index translation.
* For r≤m, if i≠p and p was not on D_{r−1}(i), no preceding bracketed part occurs. No element of the own-copy candidate list can have p on its preceding chain either, since that chain is a suffix of D_{r−1}(i). None of these entries, nor the target, is shifted. Again the same filter applies.
* Otherwise the own-copy candidate list reaches p (or starts at target p). At r=m no values are shifted. Every element of T_{m−1} before p has row-m value ≥A[L,m]>A[p,m] since P_m(L)=p. After processing p the running minimum is ≤A[p,m], so none of the earlier copies in brackets can contribute. The old G suffix is filtered as before.
* Finally let r<m in this last eligible case. Read **forward** along the chain from p through the own-copy candidates up to i, including the target. The elements that receive an increment comprise p and the initial run of following values strictly greater than A[p,r]. Indeed for any node on this line, p is retained by the backward minimum filter exactly when all intervening values and the node itself are strictly above A[p,r]. If this run does not reach the target, its first blocking value is ≤A[p,r]. It and everything after it stay unchanged. In the backward scan the minimum at this blocker is ≤A[p,r], so no shifted earlier value, nor p, nor any of the bracketed copies can contribute. For the last assertion every member of T_{r−1} before p has value >A[p,r], because p lies on D_r(L); all increments are nonnegative. This gives exactly the old selected list, with no bracketed part.
* If the run reaches the target, the whole own-copy section, including target, shifts uniformly; its filter is unchanged and the running minimum at p is A[p,r]+qΔ_r. If q>0 this equals A[L,r]+(q−1)Δ_r. Every member of T_{r−1} in copy q−1 is shifted uniformly by (q−1)Δ_r, for the same reason just given. Its filter from this current minimum is therefore exactly C_{q−1}(T_r) ending at C_{q−1}(p). Repeat down to copy 0, where the minimum is A[p,r]. The old G suffix is filtered as before. If i=p the own-copy stage simply starts at that shifted target value.

These cases prove (1). Taking first entries gives a direct parent rule. For copies q>0:

* At i=p and r<m, the new parent is C_{q−1}(P_r(L)).
* In every other case a missing parent stays missing; a parent in G stays at its **absolute** index; a parent in B translates by qb.

For nonfirst i the only potentially exceptional bracket requires p already in U_r(i), so cannot change its first element. Copy 0 and G keep their original parents.

## 3. From that rule to a single cyclic copier

The last R of L is row m at distance b; deleting it and its trailing padding leaves the lower m parent distances intact plus X's up to distance b. Those distances are exactly the ones needed at C₁(p)=L. The old p's rows at r≥m, if any, have parents in G, so their distances must increase by b. Appending p's X's and just its R's numbered m and higher does precisely that, restoring b+p=L X's. This handles m=0 and p=0 without an extra arithmetic case.

For a source i=a+j, 1≤j<b, moving to i+b leaves the distances to parents within its own standard block unchanged (they are ≤j), and increases every external distance by b (they are >j). Inserting the run just after the j-th bucket does exactly this, preserving equalities at j and giving i+b X's. At the cyclic endpoint j=b the source is the **first** column of the following standard block. Its inherited lower m distances are ≤b because P_r(L)≥p, and its remaining distances are >b because those parents lie strictly before p. Thus **the same insertion works there too**. An absent next X means no larger distance exists; pure end padding is still required. At the last batch the extra endpoint would start an unwanted new standard block; omitting it leaves exactly p+(d+1)b=L+db columns. For no-parent and d=0 the retained prefix is unchanged apart from harmless zero-row trimming.

This proves commutation with one Goucher expansion, including its observation of emptiness. Iteration matches exact primary move count and termination for all schedules supplied identically (in particular fixed d=3,4). It does not allow a policy to read forgotten numeric entries. All inductions use finite chains, bounded scans and ordinary finite list arithmetic; the statement is suitable for PA formalization, not a claim of a formalized proof.

## 4. Checks and falsifiers

[Source and independent numeric reference](z2-bm4-xr.cjs) · [runner](run-z2-bm4-xr.cjs). Run with Node. The two engines share neither parents nor cut data: the serial move sees just its word, and the numeric branch recomputes eligible indices and changes actual values, then trims zero rows. Every copy case also checks the prepared post-splice prefix against the corresponding numerical projection.

The deterministic panel passed 28,511 comparisons: 14,245 at d=3, 14,246 at d=4, 20 other boundary cases. There are 14,950 copy, 13,549 pop and 12 empty cases; 2,408 cuts at p=0; 10,016 at m=0; 2,408 with no X trim and 12,542 with positive X trim; 4,287 with fewer than m R's at p and 1,144 with at least one R retained from p. This includes all ternary rectangles of width ≤4 and height ≤2 and binary ones of height 3 at those widths, random taller inputs, a genuine crossing-parent rectangle, and bounded seed traces. These finite checks are not the proof of the all-height statement.

At h=3,d=3 the first three words are

    ##XRRR
    ##XRR#XRRX#XRRXX
    ##XRR#XRRX#XRXRX#XRXXRX#XRXXXRX

In step 1 inserting immediately after the j-th X but **before** its R's wrongly produces XXRR at column 2 instead of XRRX. Keeping the extra endpoint also fails on step 1. On step 2, skipping m+1 R's at p rather than m loses the upper parent and fails the exact comparison.

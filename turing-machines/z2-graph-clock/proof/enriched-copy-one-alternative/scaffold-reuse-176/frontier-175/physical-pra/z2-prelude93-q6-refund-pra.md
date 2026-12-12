# Exact q6 stock refund, suppression, and donor admission (PRA)

Use sole exact 93/13 raw SHA 4431b19563f6721dbf0f9039b0e29fb76a8b63ec211cac9da7b74573fd22765b, #591 91c126a983d7fae4517036501747b927962daeae. This extends the warm and counted-stock proofs, not a substitute for the remaining donor/clone termination obligations.

Entry q6 at E−1 with E blank and interval p..E−1 of the form
  27 P (1 W1)…(1 Wj) 1 S
where P and every Wi are finite words over 2/3 (possibly empty), the last 1 is at c, and S is a nonempty 5/3 word **beginning with 5**. The leftmost 5 at c+1 is indispensable to the refund route. This is a sublanguage of the prior counted-stock exit with the extra first-X stock premise established on a genuine LAST row. Denote increasing pivot R coordinates by z1,…,zk. Treat tape outside [p,E] as protected.

Exit first q23 at p+1. PRE list empty. Paint pivot 27→6, spent header at c 1→5, every stock 5→2, and precisely the first min(k, number of R in S) pivot R occurrences 3→31. Every other cell is unchanged; there is no remaining 17 or borrowed 31 at E.

## Deterministic cursor proof
- q6 walks S right-to-left; a 5 is restored to 2 and costs one step. Before processing coordinate y, all converted stock 5s are strictly right of y; every stock R is unchanged except the sole pending debt during a response.
- For a stock R at y, q6/3 lends 17 and enters q3 at y−1. q3 scans 1,2,3,5 left to owner o: p if no R was suppressed, otherwise the largest suppressed pivot coordinate. This scan cannot see any other 31 earlier, and q3/27 or q3/31 enters q8 at o+1. It has cost y−o after the issue action.
- q8 crosses ordinary X2 to endpoint v: the next still unsuppressed R if any, else the first 1 delimiting P. It either paints R→31 or leaves the 1 unchanged, then enters q0 at v+1 after v−o steps. Earlier suppressed 31s all lie at or left of v and are not read by q0. q0 traverses ordinary ink and takes first 5 at c+1. It costs c+1−v. This 5 is not yet spent: y is R and the right-to-left cursor has not reached c+1.
- q15 starts at c+2, scans exactly the intervening 3/5, and refunds at y on 17→3,L,q6, costing y−(c+1). The entire R cycle costs 1+2(y−o), next at y−1. No sentinel is issued in an R reply, even once pivot R has run out.
- At c, q6/1 writes LAST5, moving left q1; q1 scans 1/2/3/31 until p, restores 27→6 and enters q23 at p+1, with no other stopping point. If S has zero R, only 5→2 conversions and this final commit occur. If P has zero R but S has R, each R reply is the independent no-suppression q8/1 route.

Writing m=#5 in S and y_j the stock R positions in descending order, the exact time is
  m + 1 + (c−p) + Σ_j (1+2(y_j−o_j)),
where o_j=p for j=1 or k=0 and otherwise z[min(k,j−1)]. For D=E−p this is ≤ (2D+3)D+1 since stock and final sweep lengths are at most D each. Each debt pass strictly decreases a bounded cursor within a fixed phase number, and after its refund the outer stock cursor decreases. In PRA use a base-33 interval code and primitive-recursive prefix recoloring, exactly as in the counted proof. Quantifier-free induction first on scan index, then on number of processed stock cells, yields the exit, preserved tape, and empty events; it never requires the graph rewrite to complete.

Donor-facing q23 admission: if the entry head starts on l contiguous 31s, exactly l silent q23/31 steps restore them to 3 and reach the first non31. These rows leave the physical successor under q23 and do not create PRE. On the admitted interval the first non31 is 2, 3, or 1, which respectively launches the actual X copy (23/2), R copy (23/3), or next-donor header (23/1). This includes l=0; it does not prematurely claim the whole pivot suppressions are refunded if there are later separated 31s. A proof of each outbound-and-return copy loop and eventual q23/5 is still needed.

## Reproduction
  node z2-prelude93-progress-packet.cjs z2-prelude-ink-share93-13.raw
The script pins the exact bytes and runs the old 448 counted-stock cases plus 49,152 q6 cases including empty P, all-X stock, no available pivot R, multiple separated suppressions, and multiple padding columns. Each row is fetched literally; event or early/missing stop is an error. These are canaries, not the induction.

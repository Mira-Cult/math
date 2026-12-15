# Exact q23 token copy, credit return, and final cut (93/13)

Use math-wip #591 at 91c126a983d7fae4517036501747b927962daeae, z2-prelude-ink-share93-13.raw, SHA-256 4431b19563f6721dbf0f9039b0e29fb76a8b63ec211cac9da7b74573fd22765b. This packet proves arithmetic progress of specific physical legs over PRA by written quantifier-free induction. It is neither a proof of arbitrary dirty prepared execution nor a kernel check.

## q23 outbound-and-return

Let the head h read 2, 3, or 14 at q23, with true right EOF E>h and all cells strictly before h protected. The admitted suffix (h,E) is over {1,2,3,5,14,31} for 2, and over {1,2,3,5,14} for 3 or 14. No preexisting 17, 23, 32 or 6 in the suffix. The narrower R domain is important: q25 has no /31, and has **marked** /6. The q6 proof gives suppressions on a prefix of pivot R occurrences, so an unsuppressed pivot R is strictly after them. A later caller must separately license the absence of 31 for credited X from its donor-phase invariant.

* **Ordinary X2 or R3.** Issue a unique source stamp 23 or 32, respectively. The q28 (X) or q25 (R) paid right scan preserves every suffix cell, appends the copied symbol at E, and moves left into q1. The q1 left scan hits the source stamp first, restores its original symbol, and reaches q23 at h+1. Exactly 1+2(E−h) steps; single new cell at E, no other change. This also covers an empty suffix, so the first actual copy requires no prepared outbound debt.
* **Credited X14.** q23/14 writes source stamp23, and q27 preserves the suffix except that every heading1 changes to 17. q27/0 then q28/0 append exactly two X2 and leave q1 at E. Let f1>…>fb be the original heading1 positions in (h,E) and J=E+2 the first new EOF. q1 reaches the rightmost remaining 17 first, restores it to1, and starts q28 to its right. No unpaid 17 lies to the right, and all letters through J−1 are admitted q28 self loops. It appends one X at J, returning q1 at J−1, which is exactly two cells left of the new EOF J+1. For each later f_i use J_i=E+1+i. The exact Racket-chart step count (raw moves, not macro moves) is
    1 + (E−h) + 1 + Σ_i [2(J_i−f_i)−1] + [(E+2+b)−1−h].
  The last term is q1's scan through its unique source stamp once all loans are refunded. Rejoin q23 at h+1; old suffix is byte-identical; only source14→2 and 2+b appended Xs differ. In particular b=0 appends **two**, not one; a caller cannot treat 14 as a cost-free palette alias. With D=E−h and b≤D−1, a uniform bound is 8(D+1)^2.
* **Suppressed R31.** One q23/31 restores 3 and advances to q23 at h+1, appending nothing. This is not ordinary R copy.

The PRE list in all cases is empty. Every route through q25 uses only the checked ordinary suffix/read0 arms; 6 would invalidate the *event* assertion, not merely the cost bound. Use rank (outstanding heading refunds, scan phase, remaining distance); every complete refund drops the first coordinate. Tape restoration is certified by a primitive-recursive prefix mask over the protected initial byte word. Quantifier-free inductions on each distance and then the bounded roster of headings are sufficient. In particular, the extra X count follows from one paid append per actual refunded heading, not from a free count.

## Final committed graph cut
At q23/head c/read5, suppose all cells c+1..E−1 are {1,2,3} and E is blank. q23/5 installs 6, and q19 advances right through that whole suffix, recoloring 1→6 and preserving 2/3. The first q19/read0 is at E after exactly E−c steps, with old prefix untouched and PRE list empty. The stated cut is **before** taking q19/0; this avoids confusing the graph commit with cleanup or a later warm PRE.

Composition is valid on a single certified donor token roster until its next header: the q23 cursor advances by one per body token, and appended copies are to the right of the protected original LAST marker. Ordinary X can pass yet-unprocessed suppression31; ordinary R/credited X need the narrower suffix. A caller supplies the roster and those domains, not an eventual exit. The q23/1→q37/q39/q40 strict-donor header wave, which creates credits and can change header ink, is **not** one of these kernel cases. It needs its own owner proof before applying the credited case across an entire multi-donor pass. No all-graph claim or INS-wave equivalence is made.

## Four-leg packet
Use these notes in this order of dependence, not chronological stage order:
1. z2-prelude93-warm-pra.md: warm marked frame through exact archive pivot rejoin.
2. z2-prelude93-counted-stock-pra.md: real cutoff through counted stock and EOF loan refund.
3. z2-prelude93-q6-refund-pra.md: counted stock through donor admission; use first-X premise.
4. This note: donor body primitive/credit refunds and final q19 graph-cut seam.

Single command: node z2-prelude93-progress-packet.cjs z2-prelude-ink-share93-13.raw. Literal pinned-row replay: 131 warm, 448 counted-stock, 49,152 q6, 3,117 copy kernels, 1,024 final cut frames. The finite checker corroborates the formulas; the cursor proof gives the unrestricted admitted lengths.

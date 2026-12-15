# q23 strict-header wave and physical cleanup, exact 93/13

Pinned z2-prelude-ink-share93-13.raw, SHA-256 4431b19563f6721dbf0f9039b0e29fb76a8b63ec211cac9da7b74573fd22765b, math-wip #591 91c126a983d7fae4517036501747b927962daeae. Extends the four-leg PRA packet without changing any of its files.

## Header-wave contract

Enter q23 at a strict source header 1 at h. The suffix to the right has a nonempty column body, zero or more further strict headers 1 each with nonempty body, one original LAST5 at c, then a nonempty payload/clone suffix over 1,2,3 ending at true EOF E. Each strict body begins with 2 or 3; its remaining letters are 2,3,14. The following exact finite word condition is required on each:
- Start armed if first letter is 2, otherwise start unarmed. Ignore 3s. On 2, emit 14 if armed, else emit 2, then become unarmed. On 14, require unarmed, emit 2, and become armed. Entering the next column resets from its own first letter.
- Thus an armed arrival at 14 is illegal. An armed arrival at a *column boundary* is legal: q40/1 or q40/5, no hidden final redemption. In particular a body of length one is allowed.

The old prefix is protected. The exit, first q23 again, is at h+2, not h+1: the first payload token has been intentionally preclaimed. Exactly 2(E−h)+4 paid steps, PRE list []. Final tape: stamp current header 1→6; set current first payload 2; set every later strict first payload 3; transduce the remaining body letters above; preserve all intervening headings, LAST, and prior right suffix; append 1,2 at E,E+1. No loan tag remains.

Literal phases:
1. q23/1 paints7 and enters q37. q37/2 or /3 makes the first payload3 and selects q40 armed or q39 unarmed. q39/q40 physically implement the transducer; /1 passes the next heading and re-enters q37. /5 preserves LAST5, goes right to q22. This entire prefix costs c−h+1.
2. q22 runs over only 1/2/3, appends header1 at E and moves right q28, which appends 2 and turns into q1 with head E. Cost E−c+1.
3. q1 crosses only 1/2/3/5/14 until owned7, restores it to6 and enters q42 at h+1, costing E−h+1. q42/3 writes2 and advances to q23 at h+2, costing one. No other q23 is entered during any phase.

## Producer closure, then actual final cut

If all strict columns at donor admission have nonempty ordinary bodies (2/3 only), the first wave is admitted. On any admitted wave the output cannot contain consecutive 14s in the X subsequence: every new 14 disables the arm, and emitting another requires a previous 14→2, a separating X2 output. Every *later* body's first letter is stamped 3, so on the next wave it starts unarmed and the no-consecutive-14 language suffices even when its first following X is 14. This is a physically warranted subset, not a forgiving transition for q40/14. For example, body [2,14] is rejected at q40/14 and cannot be a freshly supplied strict ordinary body or a later stamped one.

In the q6→q23 admitted graph fragment, the pivot body alone can carry 31, on its prefix of R occurrences. The q23 body lemmas consume these before the first strict header, and a genuine R3 from the pivot can only be to their right. All these body moves leave original source order and LAST position fixed, even with append growth. Thus the wave's return scan never sees the former suppression, which has really been restored. Scope requires no earlier unrelated loan and at least one payload per strict source; those facts are explicit in the initial word, not conclusions from graph existence. Combining the header rule with q23 copy/refund contracts and the final q23/5 conversion gives exact q19/read0 graph cut. Define its exact tape by the deterministic left-to-right list of the declared transductions, appends, and final recolor. No theorem equating that tape to a different abstract game is needed for the native progress result.

For n=E_initial−p (p is the restored pivot) there are at most n original units to visit. Appended headers are produced only once per strict column, so at most n are added, and at any time no more than 2n original/clone heading1 cells can be loaned. Maximum EOF before the cut is therefore at most p+M where M=2n²+3n: at most n contributions of 2n+2 new cells including every ordinary append, credited append, or header-author. Per unit the previous 8(D+1)² bound, the header 2D+4 bound, and the final q19 pass are bounded by 8(M+2)². Hence 8(n+1)(M+2)² is a conservative whole donor-to-cut budget. This is elementary and independent of when the next graph move finishes. The exact elapsed time is instead the sum of the per-unit formulas evaluated on the updated EOFs.

## q19 cleanup to q12 boundary

At q19/0 at E, admit any tape with rightmost R3 at d<E, a suffix (d,E) only 2/6, and a nearest heading6 at c<d with (c,d) only 2/3. No phase tag is permitted in these scanned intervals. q19/0 moves left into q2. q2 deletes exactly trailing 2/6 and the single d's 3, entering q12 at d−1; q12 traverses ordinary 2/3 left until c. Exactly E−c steps to first q12/head c/read6: 1 + (E−d) + (d−1−c). Tape on (d−1,E] is blank, everything else preserved, PRE list empty. The exact boundary is **before** q12/6; its predecessor then distinguishes the warm vs non-warm cutoff branch. This theorem neither asserts that an arbitrary admitted donor output has such an R3 nor licenses treating missing R or heading as merely a silent graph cut.

PRA: encode the bounded tape by base-33 digits, use primitive-recursive list composition and masks, and perform quantifier-free cursor induction inside passes, then on the remaining original donor units. No fresh visits to appended rows are given to q23: the original LAST is the stop fence. The cleanup proof uses only scan distances. Written proof, not Lean.

Replay new, separate checker: node z2-prelude93-header-wave-pra.cjs z2-prelude-ink-share93-13.raw. 2,916 exact two-strict-column wave cases spanning both first-letter modes, with variable credit words and exact tape/duration; 512 exact cleanup frames. Prior packets unchanged.

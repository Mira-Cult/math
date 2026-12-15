# Counted-stock and pivot issue on the exact 93-arm chart

Chart: z2-prelude-ink-share93-13.raw, SHA-256 4431b19563f6721dbf0f9039b0e29fb76a8b63ec211cac9da7b74573fd22765b, math-wip #591 91c126a983d7fae4517036501747b927962daeae. This is the non-warm branch, distinct from the preselected archive shortcut.

## Cut contract

Enter q12 on read6 at position c with its predecessor c−1 in {2,3}. Let E be the virgin EOF to the right of c. The nonempty closed stock row [c+1,E−1] has only 2/3, with m≥1 positions x1<…<xm bearing 2; set x[m+1]=E. The m rightmost eligible headings at or left of c are h1=c>h2>…>hm, and the next heading to their left is p. These headings all bear 6; every other cell of [p,c] bears 1,2,3. Any tape outside [p,E] is protected, not consulted (in admitted whole histories E is the true EOF). This certificate is a mechanical sufficient entry language: the caller must establish this ordered eligible-suffix stock relation. It does not require that earlier headings left of p have any particular count and is not a theorem for missing pivot, arbitrary dirty starts, or warm predecessor6.

The first q6 is at E−1. Final tape is exactly input with hi 6→1, p 6→27, and xi 2→5. E is again blank, no other change; PRE list empty. Entry comparison catches the real cutoff owner, while termination and absence of PRE depend on the actual occupied interval and loan discipline, not on graph-height induction.

## Exact paid word and bound

1. q12/6 at c issues 27, moves L q25. q25/2 or /3 goes R, q25/27 restores 6 and moves R q15. Exactly 3 steps and no q25/6 read.
2. q15 crosses x1−c−1 R cells. At xi it paints 5 and moves L q3. By induction the earlier rightmost eligible headings h1,…,h[i−1] now bear 1; the nearest remaining 6 to the left is hi. q3 loops on {1,2,3,5} and consumes hi with q3/6→1,R,q0. That part costs xi−hi. q0 reaches the first counted stock x1, seeing only {1,2,3} before it. It takes q0/5 at x1 and enters q15 at x1+1 in x1−hi steps. q15 now crosses x[i+1]−x1−1 old R or counted X cells to the next untouched X, or E. Thus each burn costs exactly
   b_i = 1 + (xi−hi) + (x1−hi) + (x[i+1]−x1−1) = xi+x[i+1]−2hi.
3. q15/0 at E writes temporary 31 and moves L q1; q1 returns left through counted payload and spent headings and sees p as the nearest 6. q1/6 installs 27 and moves right q0. q0/5 at x1 reaches q15 to the right. q15 never touches the 27, sees only remaining counted stock and R3, then consumes its own temporary 31 at E, writing blank and moving L to q6. No q8 is entered and no real donor suppression31 exists anywhere in the consulted interval. This entire final clause costs 1 + (E−p) + (x1−p) + (E−x1) = 1+2(E−p).

Consequently the exact elapsed time is
   4 + (x1−c−1) + sum_(i=1)^m b_i + 2(E−p).
For D=E−p, each b_i≤2D and (x1−c−1)≤D, so time ≤4+(2m+3)D. This includes the final sentinel erasure and excludes the first q6 action. Direction and clause bounding can also be expressed lexicographically by (unspent burns, passes remaining in current burn, distance to next certified endpoint), with initial loan and final seal separate fixed lists of scans; no ordering on graph columns beyond the supplied eligible headings is needed. None of these sequences takes the only marked row q25/6.

PRA detail: use endpoint-relative head offsets and base-33 interval coding. For each bounded pass, the quantifier-free invariant is equality of the encoded tape to the input with its exact finite masked prefix update, head offset by scan index, corresponding control and empty event accumulator. At burn index i the expected tape is input with h1…h[i−1] and x1…x[i−1] recolored, and control q15 at xi; the next invariant follows by the four scans above. All masks, indexed lists (including first occurrences), sums, and event comparisons are primitive recursive; quantified bounded checks can use their primitive-recursive Boolean folds. Quantifier-free induction on the cursor and on i proves the displayed exact termination and seam, without Σ1 collection or an eventual-completion hypothesis. Cells outside the certified interval are untouched. It remains a written formalization argument, not a Lean check. A Node literal-row differential checked 448 varied prepared stock frames (varying m, gaps, and hits); it was used only as a canary for the exact formula.

Postcondition handoff: q6 is poised on the LAST payload, with spent headings, one live pivot, all actual stock counted, and no outstanding EOF loan. The next independent obligation is q6 suppression followed by q23's donor sweep; this result does not claim termination of that phase and never treats q6 as already a committed graph cut.

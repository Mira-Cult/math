# PRA finite certificate for the 93-arm warm mark-to-pivot leg

Pinned chart: math-wip #591 at 91c126a983d7fae4517036501747b927962daeae, z2-prelude-ink-share93-13.raw, SHA-256 4431b19563f6721dbf0f9039b0e29fb76a8b63ec211cac9da7b74573fd22765b. Blank 0, marked event ID 0. This is a chart-specific written proof in PRA, not a Lean kernel result.

Input certificate: state 25, head coordinate -1, complete finite tape [6,27,2,3^r] supported from -1, with r≥0. It is the warm width-two mark frame (not the cold founder); address translation preserves the proof. Exit: first state 1/head0/read27, precisely 4r+15 native steps later. Full exit tape from -1 is [6,27,2,3^(r+2),5,2], blank elsewhere. The event list, with zero-based tick relative to input, is [(0,25,-1,6,0)] and there is no halt or undefined move. This local theorem does not assert that any graph leg reaches a warm mark; authentic frame admission is separate.

## Finite cursor certificate

Below e=r+2 is the input right EOF. Each scan includes only the cells described; count its body before taking its terminal row. All row numbers and symbol names are the raw ink integers.

| Clause | Cursor/action | Paid steps |
|---|---|---:|
| 1 | 25/6 emits PRE, preserves root, enters 0 at 0; 0/27 restores header 6 and enters 25 at 1 | 2 |
| 2 | 25 scans X2 then r copies of R3; 25/0 at e appends R3 and turns left to 1 | r+2 |
| 3 | 1 scans left across r copies of R3 and X2; 1/6 at 0 stakes 27 and turns right to 0 | r+2 |
| 4 | 0 scans X2 then r+1 copies of R3; 0/0 at e+1 appends R3 and moves right to 37 | r+3 |
| 5 | 37/0 at e+2 writes 5, moves right to 28; 28/0 at e+3 writes 2 and turns left to 1 | 2 |
| 6 | 1 scans left across 5, r+2 copies of R3, and X2, reaching head0 with 27 under it; stop before taking 1/27 | r+4 |

At clause 3 head0 contains 6, so that earlier visit to (state1,head0) is not a pivot-seam exit. During clause 6 every actual traversed symbol is in the announced scan word; it cannot pass the pivot. The only visited key with a PRE is 25/6 in clause 1. The old published capped graph proof can use this leg as an explicit replacement for warm-author finite waiting: at the certified seam the three new physical cells are a second R credit and a LAST5/X2 stub, preserving the first R extension separately. It gives a primitive-recursive witness transformer for a prefix already at an authentic warm mark, yielding the graph rejoin and exact event instead of an unbounded trace search. Do not replace the donor or graph descent by this argument.

For a literal PRA formulation, encode the finite tape interval [-1,e+3] by a base-33 word and head by nonnegative offset into it. Bounded digit operations, tape write, transition, and the recursion producing the first B=4r+15 configurations are primitive recursive; no move reaches outside this interval. At each loop use the quantifier-free invariant that the current encoded word equals the known constant frame for that clause, head equals start ± i, and accumulated event list equals the known singleton prefix. The equality of entire codes subsumes range assertions; alternatively use bounded conjunction as a primitive-recursive characteristic function. Quantifier-free induction on i proves the loop invariant, and composition across six fixed clauses gives the explicit exit. A decreasing cursor is (remaining clauses, remaining paid steps of current clause), with reset only on decreasing the first component; it admits the scalar bound above because all six starting budgets are fixed functions of r. Thus no induction on graph height, event count, or well-founded play is used.

Producer binding: z2-preselected-archive-family.md authenticates 27 at the first heading and the singleton X followed by arbitrary R multiplicity. The pin's later 16→31 share changes only q15's loan producer/read and is not used by any row of these clauses. The exact chart proof above checks the replaced PRE write6, not merely the event ID. In particular an older chart erasing that root cannot be transported by the claimed step-for-step formula without its separate rejoin proof.

Replay: node z2-prelude93-warm-pra.cjs z2-prelude-ink-share93-13.raw. Independent literal-row checker verified every r=0..128 plus 2048 and 8192. These samples are regression tests, not the general proof.

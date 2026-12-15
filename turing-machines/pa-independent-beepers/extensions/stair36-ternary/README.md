# Stair-36 (ternary)

**13 working states, 3 tape symbols, 36 defined transition arms.** One head
moves left or right on a two-sided tape. It starts in state A (state 0)
at position 0 on an entirely blank tape. The sole beep is **B reading blank
(`0`) → `2LG`**: write symbol 2, move left, and enter G.

[![Transition table for the 13-state ternary beeper. The sole beep is state 1 reading blank.](atlas.svg)](atlas.svg)

## What Lean proves

- [`beeps_infinitely_often`](lean/Stair13/PA.lean#L82): for any move-count
  threshold, this exact blank-start machine beeps at or beyond it.
- [`never_stops`](lean/Stair13/PA.lean#L124): the actual run never halts
  or reaches an undefined instruction.
- [`pa_independent`](lean/Stair13/PA.lean#L161): first-order Peano
  arithmetic (PA) proves neither the recurrence sentence generated from
  this exact table nor its negation.

These are results about **marked recurrence**, not independence of ordinary
nonhalting. The proof uses the established Stair-28 ordinal schedule on
the actual ternary machine's clock via a checked refinement. It does not
identify the native beep times with those of earlier charts. No minimality
claim is made. This chart is distinct from the [five-symbol Stair-36](../stair36/).

## Literal notation

[Numeric table](machine.tm) · [Beep marker](events.tsv) · [Loader notation](loader.txt) · [Rebuild the Lean proof](lean/README.md)

```text
0LI1LJ---_2LG2RD2RH_0RF1RL1RC_2LJ2LD1RF_2LM2LI2LI_0LH1RG1RF_1RF0LK0RF_1RB2LA---_2RH2LE1RG_1RG1LD2RL_---1LA2LD_2RC1RC0RC_0RG1LE1RG
```

Rows are A through M; read slots are `0, 1, 2` with 0 the blank symbol.
`---` is an undefined slot, not a marked transition. The loader string
does not encode the beep itself; mark the arm **B / 0 → `2LG`** separately.
A beep is recorded at the configuration just before that arm fires.

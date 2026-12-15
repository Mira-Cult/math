# Reuse one ink for pivot and donor repayment

This is an ordinary one-tape blank-start Z₂ beeper: **95 defined arms, 18 working states, 13 tape symbols** (product 234). The parent is `z2-cutoff-loan94.raw`, with 94/18/14 (product 252). Exact output SHA-256 `e6691f46db362de63cbafe21bd31e678a2fa6ddd3e2ff2b8bb7e8d2e96d2d076`. Start raw q22 at cell 0, blank 0. The single marked action is unchanged: raw q25 reading 6, write 0, move right, enter q0, PRE0.

## Two physical owners, one ink

Map raw 27 (selected pivot held for settlement) to 7 (source donor held for settlement). Elsewhere map all symbols identically. On q1, both old reads write 6 and move right. Previously 7 entered q42, and 27 entered q23. The merged arm enters q42 for both. Add two q42 arms, for 1 and 2, which are exactly the old q23 actions on 1 and 2 after ink projection. The old q42/3 arm stays. One merged row and two paid branches give net +1 arm, no added working state. All other source rows agree literally under the projection. The parent's newly added cutoff loan 27 (now 7) has distinct readers q25 or q0, never q1. Its protected window ends at the next ordinary step or at the explicit post-PRE warm reset. The pre-existing q25 copy sweep never sees either old 7 or 27 before stopping, and ordinary q0 never sees the old donor loan. No ambiguity is introduced by reusing the cutoff symbol.

The fork does not depend on a finite simulation. The retired donor case first passes q37, which temporarily paints its required first X as 3; the return reaches q1/7 before q42 erases that loan. Thus the next read is 3. The selected-pivot case is before that donor wave. For a nonroot selected pivot the mandatory first X is untouched: stock writes are at actual LAST and this pivot lies strictly left of it. Its next read is 2. For a root pivot the right cell is the first nonroot header already spent to 1. Tally excludes the width-two case: q12 examines the actual last header, and if it is the adjacent first nonroot, the predecessor is the root and the stage takes PRE's renewal route, not the positive tally. This is the positive-width/first-X invariant of the eligible-header parent, not an assertion about arbitrary prepared charts.

At every parent row except the first post-settlement row, head, tick and state agree and the whole tape is the indicated pointwise projection. During that one row, the new q42 uses the disjoint input role above and exactly rejoins the old next control, motion and write under projection. The two-row induction therefore preserves every admitted stage, event and its tick. The mark axis is unchanged and no extra halt or marked transition is possible along the admitted run. Neither the blank-start theorem nor capped BM4 calibration changes. Dirty preparations violating the fork ownership are outside the transfer.

## Replay

```sh
node z2-cutoff-fork95.cjs z2-cutoff-loan94.raw --raw | cmp - z2-cutoff-fork95.raw
node z2-cutoff-fork95.cjs z2-cutoff-loan94.raw | cmp - z2-cutoff-fork95-replay.json
```

The byte builder checks the parent hash and every potentially colliding row. Exact lockstep replay reached 69 cold cuts at 5,279,929 paid steps, with 282 actual donor forks and 69 pivot forks (7 root, 62 nonroot). Both PREs are paid steps 192 and 1,678 at head −1. All 95 arms exercised across cold, H4, N4, genuine latent and mixed donor fixtures. Wrong fork controls are rejected. This is written all-stage transport with finite checks, not a Lean certificate.

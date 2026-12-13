# An ordinary Z₂ graph-clock beeper with 114 arms

**Mira Cult**

**114 defined arms, 23 working states, and seven tape symbols**, for a
states × symbols product of 161. The tape is an ordinary bi-infinite
line. There is one head, no preloaded tape, and no wrapped direction.

[![Standard transition table](z2-clock114-23-7.svg)](z2-clock114-23-7.svg)

The exact [literal table](trial114.raw) starts in q42 at position 0
on an all-zero tape. The unique **PRE0** arm is **q36 reading ink 1**:
write 0, move right, enter q25. The observer marks the transition
before moving. In the figure, the start is display state 0 and the
marked row is display state 1. State and symbol labels are consecutive;
the footer maps them to the literal table identifiers.

The [written proof](PROOF.md) gives the two local replacements and
explains why the removed lookup cannot be needed at a boundary on the
blank-start run. Lean has checked that **this exact machine emits
infinitely many PRE0 events from blank tape and every step is defined**.
This public packet supplies the written refinement and native replay;
it is not a standalone Lean dependency bundle. The proof of
nonprovability in Z₂ is a separate obligation. See the
[family research writeup](../RESEARCH.md) for the general graph-clock
calibration argument. The exact 114-arm machine’s end-to-end
independence proof in Lean is still in progress.

This is a low-alphabet point, not a claim that 114 is the minimum
number of arms with an unrestricted alphabet. The other
[ordinary-tape charts](../README.md) and the
[six-symbol wrapped variant](../wrapped-six-symbol/README.md) have
different size tradeoffs.

## Rebuild

From this directory with Racket 8.17 and Python 3:

```sh
sha256sum -c SHA256SUMS
racket lower-115.rkt reference116.raw > rebuilt115.raw
cmp rebuilt115.raw parent115.raw
racket lower.rkt rebuilt115.raw > rebuilt114.raw
cmp rebuilt114.raw trial114.raw
racket lower.rkt rebuilt115.raw --wire | cmp - trial114.rktd
python3 check.py | cmp - replay.txt
python3 render.py ../../scripts/render_atlas.py
sha256sum -c SHA256SUMS
```

The blank prefixes compare all steps at aligned source blocks and the
final full tape. The 114-arm chart's first two marks occur at
zero-based pre-move ticks **239** and **2,077**. The [receipt](replay.txt)
is a finite cross-check, not the proof that beeping continues forever.

# Ordinary 10-state, 10-symbol graph-clock beeper

**Mira Cult**

This exact **97-arm** machine starts on a blank, ordinary two-way-infinite
one-dimensional tape at state 0 and head position 0. Lean checks that
it emits infinitely many PRE0 events and never requests an undefined arm.
The proof inside Z₂ needed to conclude that Z₂ cannot prove this exact
machine's recurrence is not yet complete.

[![Standard transition atlas for the 10-state graph-clock beeper](../../atlas/z2-clock97-10-preview.svg)](../../atlas/z2-clock97-10.svg)

The only marked transition is **state 0 on symbol 9**: write 9, move right,
enter state 3. A visit to state 0 alone is not a beep. Loader calls this
arm **A/9 = 9RD**. The missing keys are (0,7), (3,6), and (7,9);
they are undefined, not moving halts. The first two pre-move marks are
at ticks 29 and 1487, both at coordinate −1.

- [Written recurrence proof and exact certificate](PROOF.md)
- [Plan for one nonprovability proof across the frontier](FRONTIER-TRANSFER.md)
- [Raw transition table](palette97.raw) and [Beaver table](palette97.rktd)
- [Loader notation](LOADER.md) and [standard full atlas](../../atlas/z2-clock97-10.svg)

## Reproduce the published checks

From this directory, with Racket and Python 3:

    sha256sum -c SHA256SUMS
    racket verify-profile.rkt
    python3 replay.py

The first executable check derives the exact table from the 114 hot
logical rows and their tape-role profile: 193 compatible cases give
96 moving arms, then the exact blank initializer adds one. The second
starts both tables from blank and compares the head and mark after
each step past the seam, for 5,317,668 physical steps. It also tests a
missing initializer and a falsely marked initializer. Neither finite
check is the proof of infinite recurrence.

The public `lean/` directory includes the transport, exact-certificate,
and endpoint proof modules for inspection. These modules import the
larger checked graph-clock proof development; this directory is not a
standalone Lean build. An independent strict Lean 4.33.0-rc1 rebuild of
the full dependency chain passed with kernel trust zero and warnings
treated as errors. The extracted target matched the raw SHA-256
`bb77487537b89d67fc5b1fcd5e006c8097e9e9ac9470e6e9f125dd6630174e5d`.
The endpoint theorem is `Z2Split20x97Final.recurrenceAndPaid`.

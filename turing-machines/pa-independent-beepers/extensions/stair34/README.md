# Stair-34 on an unwrapped two-dimensional tape

[![Stair-34 transition atlas. Only state 1 reading blank beeps.](atlas.svg)](atlas.svg)

**34 defined instruction arms, 11 working states, and 7 inks.** The
machine uses one head on the unwrapped square lattice `Z²`. It starts
at `(0,0)` in state `0` with every cell blank. Every instruction writes
one symbol, moves one square in a cardinal direction, and enters a
state. There are no prepared rails, stored programs, or external
observers. The single marked arm is **state 1 reading ink 0**.

The blank run marks infinitely often. PA does not prove that it does;
assuming PA is Σ₂-sound, PA also does not prove the contrary. PA
with arithmetical transfinite induction through the standard notation
system below ε₀ is a sufficient upper theory. The argument is specific
to this unwrapped two-dimensional model and does not assert
unrestricted minimality.

This machine replaces the earlier [35-arm staircase](../stair35/)
with a single root column grown in place. It uses the same physical
return for a genuine held height unit during an ordinary copy and for
the first blank above the real root during a restart. This changes
the actual trace and uses a new, bare canonical-word proof.

- [Literal chart](table.txt) and [marked transition](marked.tsv)
- [Readable named author](source.py)
- [Handwritten machine and ordinal proof](PROOF.md)
- [Exact 737-step prefix lower bound](EXACT_PREFIX.md):
  any deterministic controller reproducing those writes, moves and
  marks needs 34 arms. This is not a lower bound for other traces.

Run the independent Python 3.9+ checks in this directory:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py
python3 -B check_prefix.py
```

Replay reaches all 34 paid arms in 1,001 uninterrupted cuts from blank
(1,658,611 moves, marks at times 1 and 50 in that prefix), checks 23,712
warm inputs, and exercises three distinct missing-arm refusals.
The prefix checker independently verifies its finite counting
certificate. The handwritten proof, not the finite replay, establishes
infinitely many marks and the PA result.

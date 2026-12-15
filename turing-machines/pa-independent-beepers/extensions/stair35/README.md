# Stair-35 on an unwrapped two-dimensional tape

One head, eight inks, twelve working states and **35 defined instruction
arms** on the unwrapped square lattice `Z²`. The head starts at `(0,0)`
in state `0`, with every cell blank. There are no initialized rails,
implicit diagonals, stored programs, or external observers in the machine.
Each instruction reads and writes one cell, moves one square in one of
the four cardinal directions, and enters a state. `---` means undefined.

This is a transition-marked machine: the sole marked arm is
**state 1 reading ink 0**. A mark belongs to the time just before the
instruction executes, with time 0 the initial configuration. The blank
machine marks infinitely often, and PA does not prove that it does.
Assuming arithmetic Σ₂-soundness of PA, PA also does not prove the
contrary. PA with arithmetical transfinite induction through the
standard notation system below ε₀ is a sufficient upper theory.
This is a different model from a one-dimensional binary machine.
No unrestricted minimality is claimed.

- [Exact literal chart](table.txt) and [marked arm](marked.tsv).
- [Readable named author](source.py), with byte-identical chart output.
- [Handwritten proof](PROOF.md), including the native cut invariant and
  the ordinal/clock argument.
- [Exact 1,913-step physical-prefix lower bound](EXACT_PREFIX.md):
  reproducing that specific trace needs all 35 arms. It is not a
  bound for other traces.

With Python 3.9 or later, from this directory:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py
python3 -B check_prefix.py
```

The first test reads the literal chart directly. It checks the first
1,001 cut boundaries from uninterrupted blank execution
(1,634,985 moves), reaches all 35 arms, and checks 23,712 separately
prepared smooth test words. The second checks only an exact finite
trace and its counting certificate. Neither finite replay proves the
unbounded recurrence; that is the purpose of the handwritten proof.
There are no execution dependencies outside this directory.

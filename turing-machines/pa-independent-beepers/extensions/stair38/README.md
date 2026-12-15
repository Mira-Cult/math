# Stair-38

A one-dimensional, blank-start PA-independent beeper implementing the same
cut law as [Stair-26](../../machines/M26). It has **38 defined transition arms**, **11 working
states**, and **five tape symbols**. This is a different alphabet and size
measure from the 26-state binary chart (52 defined arms), not a claim of a new
binary bound or of optimality.

- [machine.tm](machine.tm) is the literal table. Read slots are in order
  `0,1,2,3,4` = `G,X,U,O,P`; `G` is the blank.
  `3L4` means write symbol 3, move left, and enter state 4.
  A `---` slot is undefined.
- [events.tsv](events.tsv) marks the single literal arm (state 1, read 0).
  The tape is two-sided and entirely blank at time 0; the head and state
  are both 0. Event times count moves **before** firing the arm.
- [PROOF.md](PROOF.md) proves the all-width simulation and the PA recurrence
  equivalence. The new proof is handwritten; the existing Lean result
  for Stair-26 is not a mechanization of this chart.

There are infinitely many marks. PA does not prove that there are infinitely
many, and if PA is Σ⁰₂-sound it does not prove that there are finitely many.
The correspondence is one new mark per original restart cluster, not
equality of the old and new clocks.

## Reproduce

From this directory in the repository, using Python 3 and the standard library:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py
```

By default the original files are resolved from `../../machines/M26/`. For a detached
copy, give the published reference files explicitly:

```sh
python3 -B replay.py --reference /path/to/M26/machine.tm /path/to/M26/events.tsv
```

To run the same new-machine checks without the original files:

```sh
python3 -B replay.py --local-only
```

To regenerate the literal source and event declaration without reading any
tables:

```sh
python3 -B replay.py --emit > generated.tm 2> generated.events.tsv
cmp machine.tm generated.tm
cmp events.tsv generated.events.tsv
```

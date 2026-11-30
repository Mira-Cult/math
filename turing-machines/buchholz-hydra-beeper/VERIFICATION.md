# Source and verification record

The machine literals and Lean theorem modules come from the research checkpoint
`ddbeac45497b8fddf7e3f650a0a4971181bc94e1`. The public release retains the
separate shared libraries and machine-specific proof package. The Lean modules
and table files are copied byte for byte. Only the Lake paths, build paths,
and explanatory documentation are adapted to this checkout. No build products
or private research notes are included.

| Literal | SHA-256 |
| --- | --- |
| [`paired-detour59.tm`](machines/paired-detour59.tm) | `c274a6cd5ae85a1d5add844ab98acf5dd6b79ee1e44c4dccab78ea0790266a70` |
| [`paired-context60.tm`](machines/paired-context60.tm) | `a0c1405e664c33a69c35523a131d37a024bf312fc7663b5d1b1898013ef4e45b` |

The formalization and proof development used AI assistance under Mira's
direction. The present packet credits model assistance at that level; the
source material does not specify model versions for individual contributions.
The mathematical antecedent is Buchholz's 1987 hydra theorem, cited in the
[writeup](README.md#why-it-works).

The release audit checks the exact theorem types, trace bindings, object
theory, and proof dependencies. The kernel build checks the formal
derivations; it is distinct from a line-by-line independent human proof
review. The result is for the displayed calculus and exact marked event,
not for every formal theory or every modification of the machine.

## Independent release checks

- Rebuilt the pinned research dependency package on Linux with release
  Lean 4.33.1. Its source audit passed across all 70 Lean files of the
  selected source workspace.
- Rebuilt this public layout separately with `lake build --wfail`.
  All 49 Lake jobs completed. Both extracted literals matched the checked-in
  bytes and SHA-256 values above. The 11 programmatically audited theorem
  declarations used no kernel axioms outside `propext`, `Classical.choice`,
  and `Quot.sound`.
- Replayed the tables separately for the first one million moves. The first
  two 59-state events were at times 2 and 308; the 60-state reference had
  events at 2 and 306. These finite traces are checks of the initialization
  and mark convention, not a substitute for the infinite-run theorem.
- The atlas tests verify every arm and the unique marked arm against the
  independent table parser.

# Packed Buchholz Hydra beepers

Two blank-tape, ordinary one-tape machines derived from the published binary [paired-context60](../machines/paired-context60.tm) Buchholz Hydra model.

| Machine | Symbols | States | Defined arms | Marked transition (state, read) |
| --- | ---: | ---: | ---: | --- |
| [B4](buchholz-77x4.tm) | 4 | 25 | 77 | [(21, 0)](buchholz-77x4.events.tsv) |
| [B6](buchholz-76x6.tm) | 6 | 24 | 76 | [(15, 0)](buchholz-76x6.events.tsv) |

Rendered atlases: [B4, 77 arms](buchholz-77x4-atlas.svg) · [B6, 76 arms](buchholz-76x6-atlas.svg).

These are **arm counts, not state counts**. Both machines start at state 0 on an all-zero two-way tape. Arms are indexed by the columns 0 through 3 or 0 through 5. Entry `wLq` or `wRq` writes w, moves one cell and enters state q. `---` is undefined. A mark is the execution of the indicated transition; it is not an arrival or a state visit.

| Symbol | Name | Logical interpretation |
| --- | --- | --- |
| 0 | G | tag/value 00; physical blank, also used for an authored closing loan |
| 1 | N | 10 |
| 2 | O | 01 |
| 3 | U | 11 |
| 4 | A0 | B6 only: a live echo loan projecting to G |
| 5 | A1 | B6 only: an authorized source or opening loan projecting to O |

The first bit in each pair is its tag (and the low bit of the symbol number). B4's private closing blank projects to O **only while its particular authored loan is live**. A prepared tape containing the same glyph is not licensed automatically.

[Written proof and exact scope](PROOF.md): all-time refinement and recurrence on blank input, followed by the arithmetic witness transfer of the original `Π¹₁-CA + BI` independence result under its existing metatheoretic hypotheses. The extension is handwritten; only the upstream M60 development is mechanically formalized. No global minimality is claimed.

## Reproduce the finite check

From this directory with Python 3's standard library:

```sh
sha256sum -c SHA256SUMS
python3 -B verify.py ../lean/BuchholzBeeper/Machine59/Table.lean ../machines/paired-context60.tm
```

The two reference files must be the versions at [public revision 8707db33…](https://github.com/Mira-Cult/math/tree/8707db33484dfd2c90483cc5771b4deff3e9f93f/turing-machines/buchholz-hydra-beeper); their bytes are pinned inside the script. If checking from a different working tree, pass paths to those reference files explicitly. The `*-roles.json` files are compact named symbolic source and allocation certificates, not machine execution logs. They give the old role/residue, packed write, move, successor and exact scalar span/mark offset for every owned arm, plus its physical state image. The checker verifies the supported image has no extra emitted arm and uses a separate scalar M60 interpreter.

Expected: **638,667** actual M60 steps and **309,505** native steps on each machine; scalar/packed heads **4619/2309**, the same entire decoded signed tape with **2,836** ones; first marks at scalar **2, 306** and native **1, 130**. All **77 and 76** paid arms are exercised. One real B6 loan is still pending at cell 2301; its placeholder correctly projects to O. This computation checks a finite prefix, not the unbounded proof.

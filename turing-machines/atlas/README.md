# Turing machine transition atlases

Every full SVG shows each defined transition at its state and read symbol.
Sparse tables also show undefined cells as dashes. Open an atlas to zoom.
Each **READ** symbol group
has separate **WRITE**, **MOVE**, and **NEXT** columns. A colored shape marks
an event on the relevant arm; the footer legend identifies the shape and its
event, including distinct shapes and colors for **BIT0** and **BIT1**. For a
designated-state observer, the state itself is highlighted instead. A tape
write does not itself emit an event. These diagrams depict transitions, not
an execution or a proof.

The read headers and write cells use a white square for tape symbol `0` and a
black square for tape symbol `1`. State and destination labels follow each source, except that the Buchholz
Hydra atlases show numbers without the source’s `q` prefix.
For multicolor tables, use the color and consecutive display number together;
the footer maps display numbers to literal source IDs. Colored event marks
belong to the observer, not to the tape alphabet.

## Featured machines

| Family | Full transition atlases | Observer |
| --- | --- | --- |
| [Collatz](../collatz/README.md) | [12-state evaluator](collatz12.svg) · [16-state cycle detector](collatz16.svg) · [17-state beeper](collatz17.svg) | The first two halt on reaching Z. The third beeps on either exit from O. |
| [PA-independent beeping](../pa-independent-beepers/README.md) | [Stair26](pa26.svg) · [27-state companion](pa26-state27.svg) | Stair26 marks state 11 on read 0; its companion highlights only state 26, and beeps upon entry. |
| [Z₂ graph clock](../z2-graph-clock/README.md) | [93 arms / 13 symbols](z2-clock93-13.svg) · [94 arms / 12 symbols](z2-clock94-12.svg) · [81 arms / 10 states](z2-clock10x10.svg) · [82 arms / 9 states](z2-clock9x10.svg) · [83 arms / 9 symbols](z2-clock10x9.svg) · [92 arms / 8 symbols](z2-clock12x8.svg) · [100 arms / 7 symbols](z2-clock15x7.svg) · [95 arms / 7 symbols](z2-clock14x7.svg) · [116 arms / 6 symbols](z2-clock20x6.svg) · [107 arms / 6 symbols](z2-clock19x6.svg) · [161 arms / 5 symbols](z2-clock34x5.svg) · [152 arms / 3 symbols](z2-clock51x3.svg) · [162 arms / 4 symbols](z2-clock41x4.svg) · [149 arms / 50×3](z2-clock50x3.svg) · [148 arms / 38×4](z2-clock38x4.svg) · [197 arms / 99×2](z2-clock99x2.svg) · [198 arms / 100×2](z2-clock100x2.svg) · [200 arms / 101×2](z2-clock101x2.svg) · [238 arms / 120×2](z2-clock120x2.svg) · [250 arms / 126×2](z2-clock126x2.svg) · [257 arms / 129×2](z2-clock129x2.svg) · [275 arms / 2 symbols](z2-clock138x2.svg) | The 93- and 94-arm charts mark q25/read6; the 81-arm chart marks q6/read3. The 9-state chart marks q0/read7; the 9-symbol chart marks q9/read4; the 8-symbol chart marks q11/read7. The 15×7 chart marks q5/read6. The 14×7 chart marks q13/read6. The 20×6 chart marks q18/read5. The 19×6 chart marks q4/read1. The 34×5 chart marks q31/read0. The 41×4, 51×3 and 138×2 charts mark q12/read1, q50/read0 and q116/read0 respectively. The 50×3 and 38×4 charts mark q32/read1 and q33/read3. The 129×2 chart marks q128/read0. The 126×2 chart marks q105/read0. The 120×2 chart marks q102/read0. The 99×2, 100×2 and 101×2 charts all mark q16/read1. |
| [Buchholz Hydra beeping](../buchholz-hydra-beeper/README.md) | [59-state beeper](buchholz59.svg) · [60-state reference](buchholz60.svg) | Only state 3 reading 0 beeps. |
| [PA soundness](../pa-soundness-236/README.md) | [M236](pa236.svg) | Four transitions emit bits for a separate ω-observer. |
| [P versus NP](../p-equals-np-285/README.md) | [285 states](pnp285.svg) | One marked transition. |
| [NP versus coNP](../np-equals-conp/README.md) | [266 states](npconp266.svg) · [284 states](npconp284.svg) | Each machine marks one transition. |

## Companions and archived verification inputs

| Source family | Full transition atlases |
| --- | --- |
| P versus NP | [286-state state-1 entry companion](pnp286.svg) |
| NP versus coNP | [267-state state-1 exit companion](npconp267.svg) · [285-state state-1 exit companion](npconp285.svg) |
| PA soundness | [237-state raw parent](pa237.svg) · [804-state binding input](pa804.svg) · [926-state binding input](pa926.svg) |

The archive entries show the output labels in the corresponding exact tables.
They do not assert separate results or transfer the M236 proof to differently
configured machines.

## Build intermediates

These seven exact tables are vendored with the 266-state NP versus coNP proof
generator. They have no separate result in this gallery: **FLAG** shows a
literal source event bit and **STATE** marks both rows of the configured state
without asserting an entry or exit observation convention.

- Original build: [269-state marked table](np-vendor269-events.svg),
  [270-state ingress prequotient](np-vendor270-ingress.svg),
  [270-state intermediate state table](np-vendor270-state.svg),
  [272-state raw control table](np-vendor272-raw.svg).
- Selected build: [267-state ingress prequotient](np-vendor267-ingress.svg),
  [270-state selected raw table](np-vendor270-selected-raw.svg).
- [277-state control-mode parent](np-vendor277-parent.svg).

## Exact sources and regeneration

The [source catalogue](catalogue.json) pins each source, its SHA-256 and its
byte-identical aliases. Each registered literal table is represented once; listed aliases are byte-identical copies. Each glyph is rendered directly from its pinned literal and observer convention.

From the repository root, with Python 3 and no third-party dependencies:

```sh
python3 turing-machines/scripts/render_atlas.py
python3 turing-machines/scripts/render_atlas.py --check
python3 turing-machines/scripts/test_render_atlas.py
```

The tests check the source inventory, exact labels and visible transitions,
not what each machine does over an infinite run.

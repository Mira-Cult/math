# Turing machine transition atlases

Every full SVG shows the literal transition for each state and each possible
read symbol. Open an atlas to zoom. Each **READ 0** and **READ 1** group
has separate **WRITE**, **MOVE**, and **NEXT** columns. A colored shape marks
an event on the relevant arm; the footer legend identifies the shape and its
event, including distinct shapes and colors for **BIT0** and **BIT1**. For a
designated-state observer, the state itself is highlighted instead. A tape
write does not itself emit an event. These diagrams depict transitions, not
an execution or a proof.

The read headers and write cells use a white square for tape symbol `0` and a
black square for tape symbol `1`. State and destination labels follow each source, except that the Buchholz
Hydra atlases show numbers without the source’s `q` prefix.
Colored event marks belong to the observer, not to the tape alphabet.

## Featured machines

| Family | Full transition atlases | Observer |
| --- | --- | --- |
| [Collatz](../collatz/README.md) | [12-state evaluator](collatz12.svg) · [16-state cycle detector](collatz16.svg) · [17-state beeper](collatz17.svg) | The first two halt on reaching Z. The third beeps on either exit from O. |
| [PA-independent beeping](../pa-independent-beepers/README.md) | [Stair26](pa26.svg) · [M27](pa27.svg) · [M28](pa28.svg) | Stair26 marks 11 / read 0; M27 marks 16 / read 0. M28 highlights only beep state 27; each entry, including a self-loop, counts. |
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
byte-identical aliases. All 25 distinct public literal tables are represented
once; ten additional paths are byte-identical copies. Each glyph is rendered directly from its pinned literal and observer convention.

From the repository root, with Python 3 and no third-party dependencies:

```sh
python3 turing-machines/scripts/render_atlas.py
python3 turing-machines/scripts/render_atlas.py --check
python3 turing-machines/scripts/test_render_atlas.py
```

The tests check the source inventory, exact labels and visible transitions,
not what each machine does over an infinite run.

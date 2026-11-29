# Turing machine transition atlases

Every full SVG shows the literal transition for each state and each possible
read symbol. Open an atlas to zoom. The choice under **READ 0** or **READ 1**
lists the symbol to write, the move (**L** or **R**), and the next state.
Badges label a halt, a beep, or an output bit. A tape write does not itself emit
an event. These diagrams depict transitions, not an execution or a proof.

## Featured machines

| Family | Full transition atlases | Observer |
| --- | --- | --- |
| [Collatz](../collatz/README.md) | [12-state evaluator](collatz12.svg) · [16-state cycle detector](collatz16.svg) · [17-state beeper](collatz17.svg) | The first two halt on reaching Z. The third beeps on either exit from O. |
| [PA-independent beeping](../pa-independent-beepers/README.md) | [M27](pa27.svg) · [M28](pa28.svg) | M27 marks only 16 / read 0. M28 beeps on every transition entering 27, including a self-loop. |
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

## Exact sources and regeneration

The [source catalogue](catalogue.json) pins each source, its SHA-256 and its
byte-identical aliases. It also lists the seven distinct vendored intermediate
or control tables used by the 266-state proof generator, which are proof
artifacts, not separate visitor-facing machines. No table, observer sidecar,
or proof file is changed.

From the repository root, with Python 3 and no third-party dependencies:

```sh
python3 turing-machines/scripts/render_atlas.py
python3 turing-machines/scripts/render_atlas.py --check
python3 turing-machines/scripts/test_render_atlas.py
```

The tests check the source inventory, exact labels and visible transitions,
not what each machine does over an infinite run.

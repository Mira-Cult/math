# Transition table: stair38

Each column is a named tape symbol. Numeric IDs in an instruction name symbols or destination states; they are not tape data. `---` is undefined. **★** marks the single beeping transition.

| State | 0 · Blank | 1 · Height unit | 2 · Delimiter | 3 · Ordinary coupon | 4 · Terminal coupon |
| ---: | --- | --- | --- | --- | --- |
| 0 | `4R1` | `3L8` | `4L9` | `4L0` | `4R0` |
| 1 | ★ `2L0` | `2R2` | `3R1` | `---` | `---` |
| 2 | `---` | `0R2` | `2R3` | `---` | `---` |
| 3 | `0R3` | `0L4` | `2L7` | `---` | `---` |
| 4 | `0L4` | `---` | `2L5` | `---` | `---` |
| 5 | `1R6` | `1L5` | `2R10` | `---` | `---` |
| 6 | `0R6` | `1R6` | `2R3` | `---` | `---` |
| 7 | `1L7` | `---` | `2L0` | `---` | `---` |
| 8 | `0R10` | `1L8` | `2L8` | `1R10` | `1R10` |
| 9 | `0R10` | `1L9` | `2L9` | `2R10` | `2L8` |
| 10 | `1R6` | `1R10` | `2R10` | `1L0` | `2L0` |

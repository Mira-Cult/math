# Examples and finite checks

The [product separator](../manuscripts/order.md#separating-two-products) and the positive-game lower bounds are mathematical proofs. These scripts construct small instances and check finite conventions in those arguments. They use only the Python standard library, require Python 3.11 or later with assertions enabled, make no downloads, and create no files. The reference run used CPython 3.12.13 on 11 December 2026.

From this directory, run these commands.

```sh
python -B check_examples.py
python -B check_shifts.py
python -B check_diagonals.py
python -B check_stages.py
```

## Marked products

[product_separator.py](product_separator.py) represents each letter by a nonnegative bit mask. Bit zero is the first predicate. A product with $`m`$ marked letters has $`m+1`$ gaps, each a set of allowed letters. Gaps may have length zero, including gaps with no allowed letters.

```python
from product_separator import Product, separate

empty = frozenset()
u = Product((1,), (empty, empty))
v = Product((0,), (empty, empty))
test = separate(u, v)
print(test.formula(1))
assert test.accepts((1,)) and not test.accepts((0,))
print(separate(v, u))
```

The result is either a pair of pointwise comparable words in the two products, or a separator with an evaluator and formula display. Pass the predicate count to `formula`. The implementation uses a shortest path in the product table and counts moves even when they preserve the formula. It does not minimize separator rank or implement the general regular-language algorithms.

## Finite checks

`check_examples.py` contains three checks.

- It considers all 292 binary products with at most two marked letters, yielding 85,264 ordered pairs. Direct reachability in the product of the pattern automata agrees with the separator table. There are 69,184 comparable pairs and 16,080 separated pairs. For each returned witness the script checks product membership and label inclusion. For each formula it checks all relevant words through length five, including the empty word, and the rank bound.
- For the [three-predicate first-error construction](../manuscripts/successor.md#three-predicates), the paired reader reaches 195 state pairs from the two left-padding letters. No reachable pair accepts below and rejects above after the right padding. This proves monotonicity for the implemented automata by finite reachability. The link between the construction and its one-predicate encoding is justified mathematically in the [paper](../paper/paper.pdf).
- For each lexicographic lower-bound example from [quantifier-rank growth](../manuscripts/rank.md), the program computes the positive two-variable game on the displayed pair. It removes position pairs that cannot answer an earlier or later move in the preceding relation. Testing the extreme compatible replies suffices. The first separating rank of a displayed pair can be smaller than the rank needed to define the whole language.

The table lists the exact finite examples checked by `check_examples.py`.

| Letters | Ordinary rank budget | Lower word length | Empty labels | First separating rank |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 2 | 1 | 2 |
| 2 | 4 | 9 | 6 | 5 |
| 2 | 8 | 35 | 28 | 16 |
| 2 | 12 | 77 | 66 | 35 |
| 4 | 5 | 69 | 35 | 20 |
| 4 | 6 | 125 | 70 | 37 |
| 8 | 3 | 44 | 9 | 7 |
| 8 | 4 | 164 | 45 | 25 |

### Shift examples

[check_shifts.py](check_shifts.py) constructs the lower and upper words from the [binary](../manuscripts/binary-lower.md) and [larger-alphabet](../manuscripts/alphabet-lower.md) lower bounds. It checks language membership and the response intervals at each displayed game rank. It omits the optional restriction to words of length at least $`2q-1`$.

| Alphabet size | $`t`$ | Lower length | Upper length | Checked rounds $`R`$ |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 235 | 307 | 8 |
| 2 | 4 | 1,235 | 1,507 | 64 |
| 2 | 6 | 3,835 | 4,435 | 216 |
| 4 | 4 | 1,825 | 2,199 | 28 |
| 4 | 6 | 9,885 | 11,335 | 162 |
| 8 | 4 | 9,989 | 12,063 | 100 |

These checks establish survival for the shown word pairs. They do not find the minimum separating rank or verify the general upper bound.

### Diagonal example

[check_diagonals.py](check_diagonals.py) samples virtual binary rectangles for $`q=1,\ldots,6`$ in the [diagonal argument](../manuscripts/alphabet-upper.md#how-many-diagonals-can-occur). Across 384 choices of rectangles and source sets, 370,637 of 2,601,490 cuts were reachable. The script checked 1,617 diagonals in cases where a reachable cut had no rich choice and lay more than $`4q`$ from both low sides. This is a finite diagnostic of the local path argument. The cut semantics, global separator, rank calculation, and packing bound are proved in the manuscript.

### Alternating-stage example

[check_stages.py](check_stages.py) checks one nonhalting run of a two-state machine whose head moves between cells zero and one in the [successor separation construction](../manuscripts/undecidable-separation.md#nonhalting-implies-nonseparation). For each radius $`1≤r≤5`$ and rank $`1≤m≤4`$, it uses $`N=r+3`$ computation steps. It checks 20 cases and compares 602,600 pairs of windows. The example exercises growth and contraction of the encoded tape string. It does not simulate the universal machine or decide separability.

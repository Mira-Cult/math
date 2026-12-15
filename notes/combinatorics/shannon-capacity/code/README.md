# Checking the marked 300-coordinate construction

## Running code

From this directory use Python 3.11 or later with only the standard library.

```sh
data_dir=$(mktemp -d)
python3 -B verify.py --fetch "$data_dir"
python3 -B verify.py "$data_dir"
```

The first invocation downloads five numerical input files not yet present,
checks their SHA-256 digests and runs the verification. The second runs
offline. One can also supply the files directly in a single directory by
basename. The pinned upstream revision, paths and hashes are in [inputs.py](inputs.py).
No external programs, downloaded code or solver outputs are executed.

## Reproducibility

The [paper](../paper/paper.pdf) gives the proof obligations and the
[references](../references.md#rectangle-inputs) give
the source attributions. Indices are zero-based. The verifier reconstructs
the pinned X002 comparison integer before building the partial code.

### Five-coordinate factors and side codes

[physical.py](physical.py) uses the arrays in [sides.json](sides.json).

1. Indices 0 through 87 name $`B,N,A,D,O,H,V,Z`$, then X002's
   `factors`. Here $`Z=(N\setminus\{4092,15643\})\cup\{6494,15685\}`$.
   Each entry `[i,x,...]` in `factors` appends a five-coordinate code
   obtained from factor $`i`$ by taking its symmetric difference
   with the listed points after $`i`$. Source $`-1`$ is the empty set.
   After these 129 definitions, index 217 denotes the all-free word.
2. Each index so far also denotes a list consisting of the one-slot
   row with that index. Each entry of `rules` defines the next list,
   starting at index 218. Each term `[i,j,...]` in a rule denotes a
   Cartesian product of previously defined lists, concatenating the
   chosen rows. Concatenate the lists for all terms to obtain the
   new list. The seven `roots` select the finished lists for widths
   3 through 9. Their row counts are
   $`25,88,254,745,2062,5110,9786`$.
3. These definitions share repeated factors and products. The checker
   tests the expanded codes in full, independently of how the lists
   were generated. The final arrays are included with this note.

### Terminal rectangles

[layout.py](layout.py) first checks the reference layout of X002.
Representation 3 uses rule `S3b` with factor indices 0, 1, 2.
Expanding the templates gives 22,001 rectangles with slot lengths
$`40,80,55,40,80,55,175,40,80,55`$.

The new construction uses [layout.json](layout.json).

- Use the 56 entries of `nodes` as a self-contained instruction list.
  A base is `["b"]`, a flip is `["f",i]`, an ordinary product is
  `["p",L,R]` and a general product is `["h",L,R,S,h,v]`, with
  horizontal and vertical modes `h` and `v`.
- Each entry of `cells` lists either one or two triples. A triple
  specifies a product of widths 35, 65, 50 by `[node,label]` pairs,
  using `[-1,"B"]` for a free slot. For an entry with two triples
  apply the partition and choice in equations (5) and (6) of the
  [argument](../paper/paper.pdf).
- Each entry of `blocks` lists cell indices for a separated union.
  Each entry of `rows` lists two block indices for a product.
  The entire array represents the separated union of these products.

[rectangles.py](rectangles.py) expands the 26 cells into 6,329
three-slot products, keeping the order of (5) and using the first
choice in (6) on a tie. Cartesian products vary the last index
fastest. The two-slot choices in (6) use the listed order of the
two summands, with the common factor first in the expansion loop.

The entry of `marks` for a cell gives runs `[j1,...,jr,n]`. For
the next `n` products of that cell mark the initial side
factors in slots `j1` through `jr` in the listed order. The slots
are numbered 1, 2, 3. A run `[n]` leaves those products unmarked.
There are 5,736 products with a first mark, including 2,190
with a second. This rule applies to the left block at anchors and
both blocks at targets. The checker
intersects masks of nonseparating entries in each slot and
tests remaining pairs at the first differing mark.

### Joint filling

[batches.py](batches.py) checks the eleven-label product `RULE`
and the seven two-letter, 12 three-letter and 29 four-letter
words in `WORDS`. They give the codes for 29 distinct lists.
`INDICES` refers to the five-coordinate factors above. In a
role pattern the bit for position `j` is 1 for `Q` and 0 for `P`,
with the least significant bit corresponding to the first position.
The checker takes integer fourth roots rounded down to bound the
weights for second marks at anchors.

[anchors.py](anchors.py) checks (10)–(13) using rational arithmetic.
Three arrays in [layout.json](layout.json) give parameters with the
common denominator `denominator`.

* `prices` lists the numerators of $`\gamma_k`$ in order of
  increasing width, $`1\le k\le9`$.
* Each entry `[n,j,...]` of `right` gives the numerator of
  $`p_{bj}`$, the zero-based distinguished index `j` and the
  ordered list $`b`$. The probabilities sum to one separately
  for each width at the distinguished index.
* Each entry `[n,...]` of `left` gives the numerator of $`\beta_b`$
  and the ordered list $`b`$.

For each weighted count in (10)–(11), `Mass` stores the weight and
the nine totals of anchor use multiplied by the corresponding
weights. The reported surplus is the first strict difference
$`|E_0|-z_0`$ in (12), scaled by $`10^{45}`$ and rounded down.

[arithmetic.py](arithmetic.py) uses exact integer masses. After
the X002 reference integer, [verify.py](verify.py) should print

```text
Base length 300
Unmarked left surplus in 10^-45 units, floored 70671277190526544
Strict lower endpoint 3.258849407268533348890148094957
```

The certificate is deterministic, with no search parameters or random
seeds. The finite checks concern separation and weight calculations.
The capacity conclusion uses both filling lemmas and the assignment
and counting argument for anchors and targets. No formalization or
audit of upstream proof software is part of this check.

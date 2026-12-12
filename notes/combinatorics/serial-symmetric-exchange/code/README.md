# Finite exchange calculations

## Running code

From the note directory run the following with standard
Python 3.11 or later. The recorded runs used CPython 3.13.5. No package
installation, external inputs or network access are needed.
The output blocks below are the recorded outputs supplied with this source
collection. The programs were not rerun for this note.

```sh
python3 code/check_prescribed.py
python3 code/rank_six.py
python3 -B code/rank_five_last.py
python3 -B code/full_cut.py
python3 -B code/rank_six_last.py
python3 -B code/almost_three.py
```

For the binary rank-seven check use C++20. The recorded run used
GCC 14.2.0, Debian package 14.2.0-19. The following commands put
the executable in a temporary directory.

```sh
work=$(mktemp -d)
g++ -O3 -std=c++20 -Wall -Wextra -pedantic code/binary_last.cpp -o "$work/binary_last"
"$work/binary_last"
```

The rank-six pair test uses both toolchains above, with the generated
input stored in the same temporary directory. The C++ search can take
several minutes on one core.

```sh
work=$(mktemp -d)
g++ -O3 -std=c++20 -Wall -Wextra -pedantic code/rank_six_pair.cpp -o "$work/rank_six_pair"
python3 -B code/rank_six_pair.py > "$work/profiles"
"$work/rank_six_pair" < "$work/profiles"
```

## Reproducibility

### Completing a matching on two cyclic intervals

The following checks use the Python and C++20 toolchains specified
above, from the note directory.

```sh
work=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -pedantic code/cube_three.cpp -o "$work/cube_three"
"$work/cube_three"
python3 -B code/cube_three_colors.py
```

`cube_three.cpp` checks the [local matroid rules](../manuscripts/cube-three.md#checking-the-matroid-rules)
using basis axioms, rank-two relations and paths on sets of at most
twelve labels. The retained cases are necessary possibilities.
It also checks the [residual circuit constraints](../manuscripts/cube-three.md#a-short-circuit-among-the-remaining-labels)
by connected components and elimination over the two-element field.
`cube_three_colors.py` checks the [color constraints and cone tests](../manuscripts/cube-three.md#checking-the-color-argument)
with integer arithmetic. Neither program takes input.

```text
rank-three matroids 487, used 171, nonserial pairs 1854
rank-four restrictions 442, nonempty 132, incidences 546
possible ordered edges 136806
circuit 27, states 78, edges 966, walks 13306, pivots 926
circuit 31, states 276, edges 4248, walks 67524, pivots 4109
squares 6065, splits 1239
adjacent square pairs 21060
endpoints permitting both jumps 7248, candidate chains 7866612
connected five-pair chains 14928 target failures 0
center requirements 90 missing centers 0
```

These finite checks support the arbitrary-rank theorem through
the separate lifting and topological arguments in the proof.

### Three exceptional rows

`almost_three.py` uses `basis_graphs` in `rank_six.py` to generate
all rank-three matroids with two given disjoint bases on six labels.
The [local transition](../manuscripts/almost-three.md#local-transition)
uses ordered pairs of these matroids with no serial path.
For each pair of such pairs agreeing on six specified triples under
the indicated duality, the program checks the necessary rank
condition in each test. On each surviving input it uses only the
forced common bases to find a path in the rank-four transition.

```text
matroids 487 nonserial pairs 1854
agreements 217278 rank compatible 9726 missing path 0
```

This is an exhaustive local check. The reduction from arbitrary
rank and the rules forcing bases are separate mathematical arguments.

### Prescribed-four counterexamples

`check_prescribed.py` builds the two pairs $`U,V`$ in
[the counterexamples](../manuscripts/prescribed-four.md), interpreting
$`2,3`$ in $`\mathbb F_4`$ as $`z,z+1`$ for $`z^2+z+1=0`$. It completes $`U`$
using the reduced row echelon form of $`V`$, in increasing free-column
order, checking $`DV^T`$ explicitly. It then tests the two actual mixed
bases at every equal-sized pair $`I,J`$ by eliminating in $`D[I,J]`$ and
$`D[I^c,J^c]`$. The count for each feasible pair sums the counts for all
one-step predecessors, starting with one at the empty pair.

```text
GF(2) rank 8 endpoints 9 prescribed paths 0 full paths 169880
GF(4) rank 7 endpoints 9 prescribed paths 0 full paths 104008
```

Here `endpoints` counts the possible partners for the first four rows
as a set, before requiring any serial order. The next count sums all
paths to these endpoints. The last counts all full orderings of the
two labeled bases with no prescription. These are checks of two
specific completions. The mathematical obstruction in the linked note
works for every allowed completion, independently of the enumeration.

### Rank six

`rank_six.py` implements the [six-row support calculation](../manuscripts/rank-six.md).
Its only inputs are the sizes and constraints specified in that proof.
The script enumerates the rank-three basis families, builds the local
list, filters the six-row arrays and checks the final path. The numbers
in the prefix list count the empty array and each successive row depth
before the final transpose filter.

```text
rank-three matroids 487
bad support patterns 1854
possible rows 1744
prefix counts [1, 29, 4998, 85696, 109727, 39351, 7344]
survivors 3
Every survivor is the cycle up to relabeling and duality
All indicated matching counts equal one
```

The rank-six proof depends on the exhaustiveness of this calculation
and the mathematical reductions in the note. No classification of
rank-six matroids or assertion about higher ranks follows from the
output alone. The repository integrity check executes none of these scripts.

### Prescribing one side of a cut

For [prescribing the last exchange](../manuscripts/rank-five-last.md),
`rank_five_last.py` uses the same local three-by-three patterns
imported from `rank_six.py`. It enumerates the arrays with a designated
first row and checks the two complementary-subarray tests in the proof.
The `-B` flag suppresses Python bytecode files.

```text
first row, possible rows, candidates, after forcing, survivors
01233 100 96074 0 0
11223 169 756249 264 0
12233 150 468928 7 0
12333 121 212433 1 0
```

For [a prescribed pair](../manuscripts/full-cut.md), `full_cut.py`
enumerates smaller-rank arrays using the two local pair patterns in
rank four and the same imported triple patterns in rank five. Its
transpose test checks both support sizes and off-diagonal intersections.

```text
rank, rows, starts, after local tests, after transpose tests
4 115 18 0 0
5 626 174 11 0
```

Each proof needs the indicated search to be exhaustive and its own
mathematical reduction from an arbitrary counterexample. Neither search
uses the six-row enumeration in `rank_six.py`.

### Prescribing the last exchange

`rank_six_last.py` checks the [six-row argument](../manuscripts/rank-six-last.md)
for moving a specified occurrence first or last. It imports the two
local list functions from `rank_six.py`. In each line after the headings
the six digits specify the order of the row kinds in the search.
The last column counts the matrices without a certified path.

```text
local pattern counts 1854 13008
order, complete arrays, after opposite checks, survivors
100000 0 0 0
000001 3607 394 0
100100 683 1 0
110100 9835 16 0
```

`binary_last.cpp` checks the [binary rank-seven result](../manuscripts/binary-seven.md)
by a separate enumeration with no inputs or nonstandard libraries.
It lists binary matrices satisfying the low-weight and distance
restrictions, in the row and column orders specified in the proof,
and tests each invertible survivor for a path starting with each
label on either side. A missing label raises an exception.

```text
rank complete tested
6 5130 1648
7 6495367 2084618
```

These are exhaustive finite checks only in conjunction with the
respective reductions. Neither calculation settles the next rank.

### Prescribing a pair in rank six

`rank_six_pair.py` produces the local pattern list from `rank_six.py`
and the two-row projections for the [prescribed-pair proof](../manuscripts/rank-six-pair.md).
`rank_six_pair.cpp` generates the rank-three matroids on six elements
and tests completions of these projections by the other four rows.
The input ends with a sentinel and a count, checked by the search.
The order of branching and the mathematical tests are given in the proof.

```text
Rank-three matroids 2053
Projection profiles 63095
Complete arrays 424766665
After row tests 786410
After triple tests 574
Survivors 0
```

The last filter is the test after a single symmetric exchange.
The conclusion needs both the reduction in the proof and exhaustive
generation and filtering. The counts provide reproducibility checks.

### A prescribed triple in a full exchange

For the [rank-six triple calculation](../manuscripts/rank-six-triple.md),
from the note directory run

```sh
work=$(mktemp -d "${TMPDIR:-/tmp}/gabow-triple.XXXXXXXX")
export TMPDIR="$work"
g++ -O3 -std=c++20 -Wall -Wextra -pedantic code/rank_six_triple.cpp -o "$work/rank_six_triple"
"$work/rank_six_triple"
```

The standalone C++20 program requires no input files. A run with
GCC 14.2.0 (Debian 14.2.0-19) took about 1.2 CPU seconds and 46 MiB
peak resident memory, excluding compilation.

```text
Matroids 2053, two given bases 487, bad patterns 1854, orbits 36
Half arrays 60711, assignments 16610815
Classes 5989, records 16177
Comparisons 1649223, covering 142765, row tests 121421, column tests 1890
Remaining 340, exceptions 0
```

The test checks the support form of the remaining arrays. The linked
proof rules them out geometrically.

### Rank seven

The [rank-seven proof](../manuscripts/rank-seven.md) uses a
four-column calculation and a test of dense supports. From the
note directory run the following with the same toolchains.

```sh
work=$(mktemp -d)
g++ -O3 -std=c++20 -Wall -Wextra -pedantic code/rank_seven_dense.cpp -o "$work/rank_seven_dense"
python3 -B code/rank_seven_lift.py
python3 -B code/rank_seven_lift.py --patterns | "$work/rank_seven_dense"
```

The Python search builds rank-three matroids on seven elements
with a fixed basis and a spanning complement. It imposes the
projection and reachability tests, then the local conditions on
each possible support array. Entries in the penultimate column
below are masks of possible cut choices, with `3` meaning both.

```text
rank-three matroids, representatives, uniform 16482 245 5380
triples, quadruples, failures 114 5661 19
**QQ *P.. QPPQ PPQP 1 degrees
**QQ PPQ. PPPQ PQQP 2 second cut
**QQ PPQ. *P.P QQPP 3 degrees
**QQ PPQ. **.P QQPP 3 remaining
**QQ *PQ. PPPQ QPQP 1 second cut
**QQ P.PQ QPPQ PPQP 1 second cut
**QQ PQPQ PPPQ PPQP 2 remaining
```

The proof eliminates the two remaining arrays. The `--patterns`
mode instead exports the 1,854 rank-three patterns from
`rank_six.py` for the dense case. The C++ program prints the
component sizes of the first missing-entry graph as one string,
the number of choices of the second graph and the number failing
the sufficient test.

```text
7 6440490 0
52 6440490 0
43 6440490 0
322 6440490 0
61 6440490 0
421 6440490 0
331 6440490 0
2221 6440490 0
```

Both enumerations rely on the reductions in the linked proof. They
do not enumerate matroids of rank seven.

### Binary ranks seven and eight

The [binary prescribed-cut and rank-eight proof](../manuscripts/binary-cut.md)
uses a C++20 search with no input files. From this note
directory run the following. The recorded build used GCC 14.2.0,
Debian package 14.2.0-19.

```sh
work=$(mktemp -d)
g++ -O3 -std=c++20 -Wall -Wextra -pedantic code/binary_full.cpp -o "$work/binary_full"
"$work/binary_full"
```

For each first row weight the program reports the number of matrices
completing the row and column ordering rules, the invertible matrices,
the matrices tested after support histogram comparisons, and successful
path searches. A failed prescription raises an error.

```text
rank 7
first complete invertible tested paths
2 41982388 13727592 3952804 158111830
3 21166638 7276004 176052 7297233
4 1498386 481284 46 2039
5 7554 2800 1 43
6 2 1 0 0
7 0 0 0 0
rank 8
first complete invertible tested paths
5 50618667 16553543 129 1335
6 44055 10890 0 0
7 2 2 1 13
8 0 0 0 0
```

The rank-seven check tests singletons, pairs and triples. The rank-eight
check tests singletons only, on dense supports. The proof handles
smaller supports separately using the four-column projection test
in [the rank-seven calculation](#rank-seven).

### Four elements spanning a prescribed pair

Run the [rank-eight support test](../manuscripts/rank-eight-sparse.md)
from the note directory using the same CPython toolchain.

```sh
python3 -B code/rank_eight_sparse.py
```

The script imports the rank-three enumeration and parallel-class
generator from `rank_seven_lift.py`. It builds rank-four candidates
by contraction and deletion and checks complementary paths across
pairs of them. An obstruction allowing the prescribed cut raises
an error.

```text
restriction types, candidates, pairs, without a path 25 3998 1153292 9568
```

The last count is before imposing the prescribed-cut condition.
No member of this last family passes that condition. The proof
uses this calculation only for the local rank-four lifting step.

### Prescribing the last exchange across a binary 3-separation

The [small-side argument](../manuscripts/binary-separation-last.md)
uses a C++20 enumeration with no inputs. From this note
directory use the following with the same GCC 14.2.0 toolchain.

```sh
work=$(mktemp -d)
g++ -O3 -std=c++20 -Wall -Wextra -pedantic code/binary_separation_last.cpp -o "$work/binary_separation_last"
"$work/binary_separation_last"
```

For each small-side rank the program reports primal matrices, pairs
and the numbers assigned by the first applicable test, in order.
A positive number of failures gives a nonzero exit status.

```text
4 D 1 pairs 1 adjacent 1 flexible 0 balanced 0 defect 0 failures 0
5 D 9 pairs 83 adjacent 74 flexible 8 balanced 1 defect 0 failures 0
6 D 168 pairs 8866 adjacent 7449 flexible 1409 balanced 8 defect 0 failures 0
7 D 10355 pairs 2735287 adjacent 2364489 flexible 369382 balanced 1024 defect 392 failures 0
```

The enumeration treats one side of the separation. Applying its local
orders to an unbounded opposite side requires the proper-minor and
defect hypotheses in the proof.

# Code and reproducibility

## Running code

The [bound above 0.401](../paper/paper.pdf) is proved in the accompanying paper. Its two C++17 certificate programs, [verify_orient.cpp](verify_orient.cpp) and [verify_adaptive.cpp](verify_adaptive.cpp), check the finite inequalities used in the proof. All grids and coefficients are included in the sources. Run from this directory with GCC, signed 128-bit integers, 64-bit words and a writable temporary directory.

```sh
set -e
work=$(mktemp -d "${TMPDIR:-/tmp}/adaptive.XXXXXXXX")
for name in verify_orient verify_adaptive; do
    g++ -std=c++17 -O2 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS \
        -fsanitize=undefined,float-cast-overflow -fno-sanitize-recover=all \
        "$name.cpp" -o "$work/$name"
    "$work/$name"
done
```

## Reproducibility

Both programs ran with exit status zero on 2026-12-12 using GCC 14.2.0
on 64-bit Debian Linux. They printed

```text
Verified 17 planes and 6786 cells per plane.
Verified 6 intervals with 1431 cells and 1024596 cell pairs.
Verified 9 intervals with 2211 cells and 2445366 cell pairs.
Verified 12 intervals with 2278 cells and 2595781 cell pairs.
All 6065743 pair tests passed.
```

Each test uses floating point only to suggest witnesses, with directed
integer bounds for every inequality. The upper check uses the minimum
of the applicable bounds over intervals sharing a grid. It covers every
unordered pair of cells with repetition, and dyadic subdivisions of the
continuous maximization variable when the full interval cannot be
verified in one step. The programs check only the finite inequalities.
The conditioning, kernel comparisons and frequency consequence require
the arguments in the linked proofs.

## Earlier bound above two fifths

Two standalone programs check the finite inequalities for the
[bound above two fifths](../manuscripts/pair-frequency.md).
[verify_psd.cpp](verify_psd.cpp) covers the lower range in the
[low conditional entropy argument](../manuscripts/low-entropy.md#the-remaining-low-range).
[verify_pairs.cpp](verify_pairs.cpp) covers the three upper ranges,
including the randomized signal. All grids, coefficients and other
inputs are in the sources. Both require C++17 with signed 128-bit
integers, and the latter also uses the GCC leading-zero intrinsic
on 64-bit words. The tested compiler was GCC 14.2.0 on 64-bit Debian Linux.

Run from this directory with a writable temporary directory.

```sh
set -e
work=$(mktemp -d "${TMPDIR:-/tmp}/frequency.XXXXXXXX")
for name in verify_psd verify_pairs; do
    g++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined \
        -fno-sanitize-recover=undefined "$name.cpp" -o "$work/$name"
    "$work/$name"
done
```

### Earlier replay

Both programs ran with exit status zero on 2026-12-11. They printed

```text
Verified 9 planes and 6786 cells per plane.
Verified 8 intervals with 2145 cells and 2301585 cell pairs.
Verified 5 intervals with 1653 cells and 1367031 cell pairs.
Verified 9 intervals with 1653 cells and 1367031 cell pairs.
All 5035647 pair tests passed.
```

For the lower range the checker covers all the listed moment intervals
and every rectangle up to symmetry. For each upper grid it checks
the scalar bounds, the corners for each entropy interval, then every
unordered pair of rectangles with repetition. The last check uses
the smallest allowance over the entropy intervals in that block.
Floating point proposes witnesses. Integer inequalities establish the
bounds for those witnesses, so successful runs need no guarantee on
the accuracy of the proposals. A failure would leave the calculation
unverified on that platform. The calculations alone do not justify
the analytic reductions or settle the sharp endpoint.

## Earlier resampling comparison

[verify-resampling.cpp](verify-resampling.cpp) checks the independent
[earlier certificate](../manuscripts/conditional-resampling.md#the-certificate)
with constant signal and a different entropy comparison. This is a
separate argument for the weaker bound above $`0.39201568`$. Run in the
same temporary directory as above.

```sh
g++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined \
    -fno-sanitize-recover=undefined verify-resampling.cpp -o "$work/verify"
"$work/verify"
```

The run on 2026-12-11 completed with exit
status zero and printed

```text
Verified 14 entropy intervals, 2346 cells, 2753031 cell pairs.
Minimum pair slack in units of 2^(-40): 43754716
```

The slack can vary across platforms with the floating-point proposals.

## Projection bound

The [projection argument](../manuscripts/projection-entropy.md) has a
separate [integer and rational check](verify-projection.py) for four
two-variable entropy bounds and the final piecewise affine estimates.
Run from this directory with Python 3.11 or later and the standard library.

```sh
python3 -B verify-projection.py
```

Python 3.13.5 on 2026-12-11 completed with exit
status zero and printed

```text
Verified 4 anchors on 4794 rectangles at depth <= 5
Verified 9 chords; minimum slack 90839827/244161150000
```

This verifies only the indicated scalar inequalities. The asymptotic
conclusion also uses the projection and counting arguments. The program
does not enumerate families or give a finite threshold for the ground
size.

## Five-occurrence bound

[verify-ratio5.py](verify-ratio5.py) checks the rational inequalities in
the [five-occurrence proof](../manuscripts/five-generators.md#5-finite-scalar-check).
The only input is the source. Run with Python 3.11 or later and the standard
library from this directory.

```sh
python3 -B verify-ratio5.py
```

Python 3.13.5 on 2026-12-12 exited successfully and printed

```text
317 patterns, 60993 cases
```

The program checks the finite tangent choices and their bounds. The application
to arbitrary incidence systems uses the sampling and entropy arguments in
the manuscript.

## Six-occurrence bound

[verify-ratio6.cpp](verify-ratio6.cpp) checks the final inequalities in
the [six-occurrence proof](../manuscripts/six-generators.md#7-integer-verification).
The grid and constants are included in the source. Run from this
directory with GCC and signed 128-bit integers.

```sh
work=$(mktemp -d "${TMPDIR:-/tmp}/six.XXXXXXXX")
g++ -std=c++17 -O3 -Wall -Wextra -Werror -Wconversion -Wshadow \
    -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fno-sanitize-recover=undefined \
    verify-ratio6.cpp -o "$work/ratio6"
"$work/ratio6"
```

GCC 14.2.0 on 2026-12-12 gave a successful run printing

```text
5: 317 patterns, 60993 cases
6: 31234 patterns, 22769586 cases
```

The five-position part uses a different inequality from the preceding
Python program. The calculation checks the local estimates after
rounding. The theorem also requires the conditional entropy argument
and the existence of compatible weights.

## Seven-occurrence bound

[verify-ratio7.cpp](verify-ratio7.cpp) checks the rounded patterns in
the [seven-occurrence proof](../manuscripts/seven-generators.md).
From this directory with GCC and signed 128-bit integers run

```sh
work=$(mktemp -d "${TMPDIR:-/tmp}/seven.XXXXXXXX")
g++ -std=c++17 -Wall -Wextra -Werror -O3 -D_GLIBCXX_ASSERTIONS \
    -fsanitize=undefined,float-cast-overflow -fno-sanitize-recover=all \
    verify-ratio7.cpp -o "$work/ratio7"
"$work/ratio7"
```

GCC 14.2.0 on 2026-12-12 exited successfully and printed

```text
k=2  patterns=7  high=27  low=53
k=3  patterns=98  high=756  low=2422
k=4  patterns=509  high=7415  low=35854
k=5  patterns=1132  high=29166  low=204074
k=6  patterns=2319  high=100743  low=995698
k=7  patterns=1805  high=114750  low=1506886
```

The program has no external inputs. Floating point proposes witnesses,
so another compiler or math library could fail to find them. It uses
integer arithmetic to validate each witness and check all required
inequalities. The proof also requires the probabilistic argument and
rounding estimates.

## Sparse entropy bound

[verify_sparse.cpp](verify_sparse.cpp) checks the finite inequalities
in the [sharp entropy proof](../manuscripts/sparse-tenth.md). It uses
no external data and requires C++17 with signed 128-bit integers.
From this directory run

```sh
work=$(mktemp -d "${TMPDIR:-/tmp}/sparse.XXXXXXXX")
g++ -std=c++17 -O2 -Wall -Wextra -Werror -D_GLIBCXX_ASSERTIONS \
    -fsanitize=undefined -fno-sanitize-recover=all verify_sparse.cpp \
    -o "$work/sparse"
"$work/sparse"
```

GCC 14.2.0 on 2026-12-12 exited successfully and
printed

```text
Verified all positive-pair and three-block inequalities.
```

This covers the normalized divergence comparisons, the correlated-pair
inequalities for the eight listed sample counts and the three ranges
that require pairwise independent blocks. The program verifies the
finite estimates with integer arithmetic. It does not sample any
families. The probability laws, entropy comparison and characterization
of equality require the mathematical argument.

## Third frequent column

[verify-third.py](verify-third.py) checks the finite scalar bounds
in the [third-column proof](../manuscripts/third-column.md#scalar-bounds)
using rational arithmetic and the standard library. With Python 3.11 or
later run

```sh
python3 -B verify-third.py
```

Python 3.13.5 on 2026-12-12 exited successfully and printed

```text
Pair loss: 10 powers on 32 intervals each, and all later powers
Entropy gain: 12 endpoints, powers 2 through 17 and full tail
```

This checks the polynomial signs and logarithmic bounds used in the
scalar estimates. The reduction to those estimates uses the universal
distribution for random families and the pattern and entropy arguments.

## Linear generators

[verify-linear.py](verify-linear.py) checks the finite inequalities
in the [linear generator proof](../manuscripts/linear-generators.md).
With Python 3.11 or later run

```sh
python3 -B verify-linear.py
```

Python 3.13.5 on 2026-12-12 exited successfully and printed

```text
weighted truncations 2040
maximum rank 5 truncations 2135 cutoff 23
maximum rank 6 truncations 27555 cutoff 54
```

The tables give explicit nonnegative integer multipliers for (5)
in order of increasing generator size starting at nine. They were
chosen by exploratory linear optimization. The check uses only the
listed witnesses and standard-library integer arithmetic, including
for the two substitutions into (6). The reduction to truncated
classes, the counting inequalities and the infinite tail are proved
in the manuscript.

The second script [verify-cross.py](verify-cross.py) checks (7)
in combination with the earlier bounds for seven occurrences, using
the listed integer witnesses and one cutoff. Run

```sh
python3 -B verify-cross.py
```

Python 3.13.5 on 2026-12-12 gave exit zero and printed

```text
rank 7 truncations 325335 cutoff 124
```

[verify-linear-entropy.py](verify-linear-entropy.py) checks the remaining
[entropy and counting inequalities](../manuscripts/linear-generators.md#entropy-of-the-admissible-sets)
for eight through eleven occurrences. It uses standard-library integer
and rational arithmetic with the predictor weights and multipliers
listed in the script. Run

```sh
python3 -B verify-linear-entropy.py
```

Python 3.13.5 on 2026-12-12 exited successfully and printed

```text
r=8, truncations=804, lower >= 419586, upper <= 393476 millionths
r=9, truncations=804, lower >= 413583, upper <= 385087 millionths
r=10, truncations=804, lower >= 401400, upper <= 379025 millionths
r=11, truncations=804, lower >= 380770, upper <= 374434 millionths
```

These are 3,216 local truncations for sizes nine through sixteen.
The lower and upper bounds use (10) and (11) for every size at
least seventeen. The proof supplies the reduction and logarithmic
remainder estimates.

## Three occurrences at small sizes

[verify-stars.py](verify-stars.py) uses Python 3.11 or later and reads
the two tables directly from [the manuscript](../manuscripts/linear-triples.md).
It interprets their numbers as rational data. Run

```sh
python3 -B verify-stars.py
```

On 2026-12-12 Python 3.13.5 exited successfully and printed

```text
k=6: 4 x 21 comparisons, k=5: 5 x 15 comparisons, scalar bounds passed
```

The check covers the two sets of multipliers, the power inequalities
for the exponent $`29/100`$, the overlap estimates and final constants.
The combinatorial arguments and the disjoint-pair inequality are in
the manuscript.

For [size five with no girth assumption](../manuscripts/linear-five.md),
run [check-linear-five.py](check-linear-five.py) with Python 3.11 or later.

```sh
python3 -B check-linear-five.py
```

Python 3.13.5 on 2026-12-12 gave exit zero and printed

```text
Removal inequalities 486
Pair inequalities 54
Restoration inequalities 45
All checks passed
```

The program uses standard-library rational arithmetic to verify the
listed multipliers, product bounds, mask averages and numerical
comparisons. The proof that the inequalities apply to the counts is
in the manuscript.

For [sizes three and four with local cycle restrictions](../manuscripts/linear-eight.md),
run [check-linear-eight.py](check-linear-eight.py) with Python 3.11 or later.

```sh
python3 -B check-linear-eight.py
```

Python 3.13.5 on 2026-12-12 gave exit zero and printed

```text
m=2, tangents=8, scalar comparisons=134, ratio bound=1012675/1000000
m=3, tangents=10, scalar comparisons=172, ratio bound=1005642/1000000
```

The check verifies the tangents and the pointwise combinations of
status inequalities using the supplied integer coefficients. The
local restrictions, status counts and lift arguments are mathematical
inputs.

## Four occurrences and generator sizes through six

[verify-local6.cpp](verify-local6.cpp) checks the
[local scores and downsets](../manuscripts/local-generators6.md)
using the separate minimizations for the different classes.
From this directory, run

```sh
work=$(mktemp -d "${TMPDIR:-/tmp}/local6.XXXXXXXX")
g++ -std=c++17 -O2 -Wall -Wextra -Werror -pedantic -D_GLIBCXX_ASSERTIONS \
    -fsanitize=undefined -fno-sanitize-recover=all verify-local6.cpp -o "$work/verify-local6"
"$work/verify-local6"
```

GCC 14.2.0 on 2026-12-12 gave exit zero with

```text
k=3 links=168 minimum=216
k=4 links=1516 minimum=192
k=5 links=20934 minimum=216
k=6 links=384116 minimum=168
```

The counts refer to pairs of a multiset of masks and a parent count.
The lower bound is in units of $`1/12`$ and is minimized over all the
downsets in the proof. The check needs no input files.

## Four occurrences and generator sizes through five

[verify-local.cpp](verify-local.cpp) checks all local intersections and
downsets for the [bounded size proof](../manuscripts/local-generators.md).
Compile and run with

```sh
work=$(mktemp -d "${TMPDIR:-/tmp}/local.XXXXXXXX")
g++ -std=c++17 -O2 -Wall -Wextra -Werror -pedantic -D_GLIBCXX_ASSERTIONS \
    -fsanitize=undefined -fno-sanitize-recover=all verify-local.cpp -o "$work/verify-local"
"$work/verify-local"
```

The command creates a writable directory under `TMPDIR` or `/tmp`.
GCC 14.2.0 on 2026-12-12 gave exit zero with

```text
k=3 links=1853 minimum=228
k=4 links=51163 minimum=228
k=5 links=2202951 minimum=192
```

These are counts of tested local patterns with possible repetitions,
and minimum scores in units of $`1/12`$. The test needs no input files.
It does not enumerate families. The preimage bound, the transfer of
weight between vertices and coverage of all needed patterns are
mathematical parts of the proof.


Each program checks finite arithmetic inequalities used in the linked mathematical argument. A successful run does not by itself establish the theorem. The proof in the corresponding manuscript supplies the reductions, probability and entropy arguments, and the implication from the checked inequalities.

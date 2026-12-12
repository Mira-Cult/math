# Exact-arithmetic replay

These files reproduce the finite calculations used in the accompanying proofs. They use Python 3.11 or later. The C++ programs require a C++17 compiler with signed and unsigned 128-bit integer support. Run commands from this directory. Create build products and generated tables in a temporary directory.

The prefix and eventual-constituent complexity theorems are mathematical algorithms. No executable implementation of the general prefix algorithm is supplied. The programs here check the finite signed-collision, polyhedral, residue, and rational-inequality calculations for the displayed terms and packing bounds.

## Sixth term and all orders

```sh
python3 -B sixth.py
python3 -B all_orders.py
python3 -B small.py
```

`sixth.py` checks the finite limiting configurations, integer offset systems, and period-30 digit table. `all_orders.py` checks all symbolic windows for the sixth term and its candidate fifth-term input. `small.py` directly constructs the terms through the sixth for orders 2 through 29 and verifies the exceptions and strict increase.

## Seventh term and complete decrease range

```sh
python3 -B seventh.py
python3 -B exact_seventh.py --table
python3 -B all_seventh.py > cases
g++ -std=c++17 -O3 -Wall -Wextra earlier_seventh.cpp -o earlier
./earlier < cases
```

The first command checks the leading digit configurations. `exact_seventh.py` emits the 135 eventual affine rows and checks their integer offsets and signs. The last two commands verify the all-order formula from 92 and the complete decrease classification.

For the first descent, compile `first_descent.cpp` and feed its input from `descent_input.py`:

```sh
g++ -std=c++17 -O3 -Wall -Wextra first_descent.cpp -o first
python3 -B descent_input.py | ./first > prefix
python3 -B exact_seventh.py --compare prefix --table
```

## Eighth through tenth terms

```sh
g++ -std=c++17 -O3 -Wall -Wextra eighth.cpp -o eighth
./eighth
./eighth --points > points
python3 -B exact_eighth.py points --table
g++ -std=c++17 -O3 -Wall -Wextra ninth.cpp -o ninth
./ninth
./ninth --local
python3 -B exact_ninth.py points --table
g++ -std=c++17 -O3 -Wall -Wextra tenth.cpp -o tenth
./tenth
python3 -B tenth.py points --table > tenth-table
python3 -B eleventh_bound.py
```

`eighth.cpp`, `ninth.cpp`, and `tenth.cpp` certify the continuous leading-point searches and the finite carry systems. The Python generators emit the 350 eighth-term, 4300 ninth-term, and 57000 tenth-term intercept rows. `eleventh_bound.py` checks two feasible witnesses for the eleventh-term coefficient comparison. These statements do not assert an optimal eleventh coefficient.

## Span, packing, and ratio certificates

```sh
python3 -B packing.py
python3 -B spectral.py
python3 -B cutoff.py
python3 -B conditional.py
python3 -B finite_labels.py
python3 -B averaging.py
python3 -B kissing.py
python3 -B matrix_kissing.py
python3 -B uniform.py
python3 -B third.py
python3 -B all_ratios.py
python3 -B quarter.py
python3 -B windows.py
```

These checks use rational or integer arithmetic for the stated certificates. `spectral.py` evaluates the polynomial-kernel bounds, `conditional.py` checks auxiliary-label data, and `averaging.py` checks the translation-averaged finite estimates. `matrix-kissing.txt` is the exact input certificate for the matrix cross-polytope estimate. `matrix_search.py` uses NumPy only to search for candidate data and is not part of the proof.

## First failure of the printed coefficient

The index-eleven and index-twelve continuous certificates are checked in 24 independent slabs. This replay can be lengthy.

```sh
set -eu
build=$(mktemp -d)
python3 -B eleventh_bound.py
python3 -B first_failure.py 11 > "$build/case11"
python3 -B first_failure.py 12 > "$build/case12"
c++ -std=c++17 -O3 -Wall -Wextra first_failure.cpp -o "$build/check"
for i in 0 1 2 3 4 5 6 7; do
  "$build/check" 11 "$i" < "$build/case11"
done
for i in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; do
  "$build/check" 12 "$i" < "$build/case12"
done
```

The first test localizes the unique feasible leading point. The second excludes a smaller top coefficient. Together they prove a strict gap above the printed $`T_{11}`$ for all sufficiently large orders in the specified residue classes. The finite slab checks certify continuous regions. They do not extrapolate from sampled greedy terms.

## Evidence limits

The proof pages state which analytic reduction makes each finite computation exhaustive. Integer or rational output alone does not prove the corresponding theorem. These programs are not formal proof-checker inputs. The note author did not run these replay commands while preparing the exposition. The staging coordinator handles repository-level checks separately.

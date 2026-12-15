# Exact-check code

These scripts use Python 3.11 or newer and only the standard library. Run them from the `sidorenko` directory:

```sh
python3 code/verify_mobius10_controls.py
python3 code/verify_rank6.py
python3 code/verify_rank_local.py
python3 code/verify_rank2_c4.py
python3 code/verify_twelve_activation.py
python3 code/verify_twelve_entropy.py
python3 code/verify_twelve_affine.py
python3 code/verify_five_by_five.py
```

Each file builds its input from data in the script. No downloaded table or random seed is needed. The files check finite arithmetic or combinatorics. They do not prove the analytic inequalities or general theorems that use those calculations.

## What each checker covers

- [`verify_five_by_five.py`](verify_five_by_five.py) enumerates the symmetry classes of five neighborhoods on a five-point side after restricting degrees to two through four. It checks connectivity, the block-tree criterion, and the listed part-preserving reflections. Its final assertions record the counts $`316,311,15,5`$ and the five residual row lists in the [minimum-order reduction](../proofs/five-by-five-reduction.md). The mathematical proofs of the structural criteria are in the linked manuscripts.
- [`verify_mobius10_controls.py`](verify_mobius10_controls.py) evaluates $`t(H_0,A)-t(K_2,A)^{15}`$ exactly for rational symmetric matrices by a five-tuple transfer contraction. Its constant and three-by-three kernels are finite controls. They do not decide the fixed-graph question.
- [`verify_rank6.py`](verify_rank6.py) checks 232 preliminary scalar intervals and 1,710 terminal rectangles used in the [rank-six proof](../proofs/rank-six-sidorenko.md). It does not check the analytic inequalities that reduce the theorem to these regions.
- [`verify_rank_local.py`](verify_rank_local.py) enumerates the 15-edge subsets used in the [fixed-rank local estimate](../proofs/rank-local-small-c4.md). It checks five squares, five two-square unions, 613 other leafless proper subsets and one full graph. Hölder and limiting arguments remain mathematical inputs.
- [`verify_rank2_c4.py`](verify_rank2_c4.py) enumerates all $`2^{15}`$ edge subsets and checks the exact rank-two moment polynomial, its 25 positive Bernstein coefficients and the final factorization in the [rank-two proof](../proofs/rank-two-four-cycle.md). It does not prove the analytic rank reduction.
- [`verify_twelve_activation.py`](verify_twelve_activation.py) rebuilds the six-point, six-face graph from the displayed cyclic face boundaries. It checks incidences, boundary-edge multiplicities, stable cells, the two color-preserving endomorphisms, self-duality and the square-support identity for the [rank-layer activation route](../proofs/twelve-activation.md). It does not prove the analytic rank-layer limit.
- [`verify_twelve_entropy.py`](verify_twelve_entropy.py) replays the integer linear certificate in the [singular-configuration entropy proof](../proofs/twelve-entropy.md). The local geometric estimates and the entropy argument are proved separately in that manuscript.
- [`verify_twelve_affine.py`](verify_twelve_affine.py) checks 2,471 ordered partition profiles and the unique minimizing stable-cell lists used in the paper's [characteristic-two affine construction](../paper/paper.pdf). On Python 3.12.13 the script reports profile counts by saving $`[(0,1),(1,44),(2,346),(3,936),(4,825),(5,272),(6,44),(7,3)]`$ and the minimum penalty 98 at the two displayed cells. The script does not verify the analytic Fourier count or the final host density proof.

## Limits of the checks

An exact finite enumeration establishes only the finite statement encoded by that enumeration. The graphon inequalities, transfer arguments, limiting estimates, and existence of the explicit host are proved in the paper and manuscripts. No script in this directory is a formal proof assistant development. The main paper gives the adjacency rule and the exact density calculation for the simple host.

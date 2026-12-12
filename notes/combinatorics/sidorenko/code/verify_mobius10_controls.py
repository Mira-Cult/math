#!/usr/bin/env python3
r"""Exact Fraction evaluator for t(K_{5,5} \ C_10, A) vs t(K_2, A)^15 on rational host matrices."""
from __future__ import annotations
from fractions import Fraction
import itertools

# Left vertices l in {0..4}, Right vertices r in {0..4}; edge iff (r - l) mod 5 not in {0, 1}.
RIGHT_NEIGHBORS = [
    tuple(r for r in range(5) if (r - l) % 5 not in (0, 1))
    for l in range(5)
]


def verify_graph_structure() -> None:
    edges = [(l, r) for l in range(5) for r in RIGHT_NEIGHBORS[l]]
    assert len(edges) == 15
    for l in range(5):
        assert len(RIGHT_NEIGHBORS[l]) == 3
    for r in range(5):
        assert sum(1 for l in range(5) if r in RIGHT_NEIGHBORS[l]) == 3


def hom_density_mobius10(mat: list[list[Fraction]]) -> tuple[Fraction, Fraction]:
    """Return (t(H_0, A), t(K_2, A)^15) in exact Fraction arithmetic via n^5 right-side assignments and O(n^6) arithmetic operations."""
    n = len(mat)
    assert n >= 1 and all(len(row) == n for row in mat)
    for i in range(n):
        for j in range(n):
            assert mat[i][j] == mat[j][i] and mat[i][j] >= 0, "host matrix must be symmetric nonnegative"
    edge_sum = sum((mat[i][j] for i in range(n) for j in range(n)), Fraction(0))
    t_k2 = edge_sum / Fraction(n * n)

    # For fixed right assignment (y_0, ..., y_4) in [n]^5, left vertices l_0..l_4 choose independently!
    total = Fraction(0)
    for y in itertools.product(range(n), repeat=5):
        prod_left = Fraction(1)
        for l in range(5):
            r0, r1, r2 = RIGHT_NEIGHBORS[l]
            s_l = Fraction(0)
            for x in range(n):
                s_l += mat[x][y[r0]] * mat[x][y[r1]] * mat[x][y[r2]]
            prod_left *= s_l
            if prod_left == 0:
                break
        total += prod_left
    t_h0 = total / Fraction(n**10)
    return t_h0, t_k2**15


def main() -> None:
    verify_graph_structure()
    # Control 1: constant kernel A_{ij} = 3/7 -> exact equality
    c1 = [[Fraction(3, 7)] * 2 for _ in range(2)]
    th, tk = hom_density_mobius10(c1)
    assert th == tk == Fraction(3, 7) ** 15

    # Control 2: nonconstant symmetric 3x3 nonnegative step kernel -> Sidorenko excess >= 0
    c2 = [
        [Fraction(1, 5), Fraction(4, 5), Fraction(2, 5)],
        [Fraction(4, 5), Fraction(1, 10), Fraction(7, 10)],
        [Fraction(2, 5), Fraction(7, 10), Fraction(3, 5)],
    ]
    th2, tk2 = hom_density_mobius10(c2)
    assert th2 > tk2, f"unexpected violation on 3x3 control: {th2} vs {tk2}"
    print(f"Verified K_{{5,5}} \\ C_10 exact evaluator: 3x3 control excess = {float(th2 - tk2):.6e} > 0.")


if __name__ == "__main__":
    main()

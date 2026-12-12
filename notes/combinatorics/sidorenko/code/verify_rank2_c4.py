"""Exact finite certificate for the rank-two four-cycle comparison.

Python 3.11+.  Enumerates the 15-edge graph and checks the displayed
moment expansion, Bernstein coefficients, and final factorization.
No floating-point arithmetic is used.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from math import comb

EDGES = tuple((i, (i + offset) % 5) for i in range(5) for offset in (-1, 0, 1))

# Terms (coefficient, s exponent, A exponent, B exponent) in (3).
MOMENT_TERMS = (
    (1, 0, 0, 0),
    (5, 4, 0, 0),
    (15, 6, 0, 0),
    (5, 7, 1, 0),
    (30, 8, 0, 0), (5, 8, 0, 1),
    (60, 9, 1, 0),
    (13, 10, 0, 0), (35, 10, 0, 1), (15, 10, 2, 0),
    (95, 11, 1, 0), (30, 11, 1, 1),
    (145, 12, 2, 0), (5, 12, 2, 1),
    (75, 13, 3, 0),
    (15, 14, 4, 0),
    (1, 15, 5, 0),
)

Q_TERMS = (
    (15, 0, 0), (-5, 0, 1),
    (10, 1, 1),
    (20, 2, 0), (-60, 2, 1), (15, 2, 2),
    (70, 3, 1), (-60, 3, 2), (10, 3, 3),
    (13, 4, 0), (-95, 4, 1), (145, 4, 2),
    (-75, 4, 3), (15, 4, 4), (-1, 4, 5),
    (-10, 6, 0), (-5, 10, 0), (-1, 14, 0),
)

BERNSTEIN = (
    (5, 5, 5, 5, 5),
    (Fraction(5, 2),) * 5,
    (10, Fraction(35, 4), Fraction(15, 2), Fraction(25, 4), 5),
    (10, Fraction(55, 4), Fraction(65, 4), Fraction(35, 2), Fraction(35, 2)),
    (80, 30, Fraction(25, 2), Fraction(25, 2), 20),
)

R_COEFFS = (9, 19, -6, 14, 16, 16, 6, 6, 6, 6, 1, 1, 1, 1)


def coefficient_table():
    counts = Counter()
    for mask in range(1 << len(EDGES)):
        left = [0] * 5
        right = [0] * 5
        edge_count = 0
        for bit, (u, v) in enumerate(EDGES):
            if (mask >> bit) & 1:
                left[u] += 1
                right[v] += 1
                edge_count += 1
        if 1 in left or 1 in right:
            continue
        counts[(edge_count, left.count(3), right.count(3))] += 1
    return counts


def target_table():
    counts = defaultdict(int)
    for coefficient, edge_count, a_power, b_power in MOMENT_TERMS:
        for number_of_a_squares in range(b_power + 1):
            counts[(
                edge_count,
                a_power + 2 * number_of_a_squares,
                a_power + 2 * (b_power - number_of_a_squares),
            )] += coefficient * comb(b_power, number_of_a_squares)
    return {key: value for key, value in counts.items() if value}


def comparison_polynomial():
    # After A=-t/s and B=2t/s, divide t(H)-(1+s^4)^5 by s^6.
    q = defaultdict(Fraction)
    for coefficient, s_power, a_power, b_power in MOMENT_TERMS:
        q[(s_power - a_power - b_power - 6, a_power + b_power)] += (
            Fraction(coefficient) * (-1) ** a_power * 2 ** b_power
        )
    for k in range(6):
        q[(4 * k - 6, 0)] -= comb(5, k)
    return {key: value for key, value in q.items() if value}


def bernstein_coefficients(q):
    derivative = defaultdict(Fraction)
    for (s_power, t_power), coefficient in q.items():
        if t_power:
            derivative[(s_power, t_power - 1)] -= coefficient * t_power
    assert all(0 <= p <= 4 and 0 <= q <= 4 for p, q in derivative)
    return tuple(
        tuple(
            sum(
                coefficient
                * Fraction(comb(i, p), comb(4, p))
                * Fraction(comb(j, q), comb(4, q))
                for (p, q), coefficient in derivative.items()
                if i >= p and j >= q
            )
            for j in range(5)
        )
        for i in range(5)
    )


def check():
    actual = coefficient_table()
    assert actual == target_table(), (actual, target_table())
    q = comparison_polynomial()
    expected_q = defaultdict(Fraction)
    for coefficient, s_power, t_power in Q_TERMS:
        expected_q[(s_power, t_power)] += coefficient
    assert q == {key: value for key, value in expected_q.items() if value}
    assert bernstein_coefficients(q) == BERNSTEIN
    assert min(value for row in BERNSTEIN for value in row) == Fraction(5, 2)

    at_one = defaultdict(Fraction)
    for (s_power, _), coefficient in q.items():
        at_one[s_power] += coefficient
    at_one[0] -= 1
    factor = defaultdict(Fraction)
    for power, coefficient in enumerate(R_COEFFS):
        factor[power] += coefficient
        factor[power + 1] -= coefficient
    assert {k: v for k, v in at_one.items() if v} == {
        k: v for k, v in factor.items() if v
    }
    print(
        f"Verified {sum(actual.values())} contributing edge subsets, "
        "25 positive Bernstein coefficients, and the final factorization."
    )


if __name__ == "__main__":
    check()

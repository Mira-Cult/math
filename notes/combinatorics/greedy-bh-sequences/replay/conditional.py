"""Exact lower bound in CONDITIONAL.md. Python 3.11+, no external packages."""

from fractions import Fraction as Q
from math import isqrt

from packing import log_upper

N = 512
SCALE = 10**12
# Parity of first column, coefficients on that parity, then on the other.
ROWS = (
    (0, (-968, 124, 38, 18, 10, 6, 3), (57, 13, 6, 3, 2, 1, 1)),
    (1, (-925, -31, -6, -1, 0, 0, 0), (-156, 29, 12, 7, 4, 2, 1)),
    (0, (22, 705, 111, 40, 19, 10, 5), (170, 20, 4, 1, 0, 0, 0)),
    (1, (13, -538, -138, -58, -29, -16, -8), (-15, -124, -37, -15, -7, -4, -2)),
    (1, (-74, -22, 0, 0, 0, 0, 0), (145, -31, -8, -5, -3, -1, -1)),
    (0, (-1, 48, -422, -140, -64, -33, -17), (-15, -85, -40, -19, -10, -5, -3)),
    (1, (2, -68, 340, 134, 64, 33, 17), (0, 9, 60, 36, 19, 10, 6)),
    (0, (1, -8, -83, 278, 122, 59, 30), (23, 4, 43, 31, 17, 9, 5)),
    (0, (1, -54, -10, -49, -19, -9, -4), (140, -8, -14, -9, -5, -2, -1)),
    (1, (1, -1, -86, 241, 113, 56, 28), (0, 5, 2, 34, 27, 15, 8)),
    (0, (0, -1, 0, 86, -210, -103, -50), (0, -3, -1, -26, -24, -14, -7)),
    (1, (-1, 26, 10, 61, -111, -60, -25), (-3, -89, 1, 4, -11, -12, -7)),
    (1, (0, -22, -9, 59, -150, -75, -31), (2, 69, -4, -3, -19, -17, -9)),
    (0, (0, -1, 0, -1, 79, -174, -67), (0, -2, -2, 1, -17, -16, -8)),
)


def factors(i):
    """Return the two columns of the integer matrix V_i."""
    x = Q(2 * i + 1 - N, N)
    basis = [Q(1), x]
    for j in range(1, 13):
        basis.append(((2 * j + 1) * x * basis[-1] - j * basis[-2]) / (j + 1))

    def entry(parity, coefficients):
        return round(
            10 * sum(a * b for a, b in zip(coefficients, basis[parity::2], strict=True))
        )

    return ([entry(s, a) for s, a, b in ROWS], [entry(1 - s, b) for s, a, b in ROWS])


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def outer(v, w):
    return [x * y for x in v for y in w]


def add(a, b):
    return [x + y for x, y in zip(a, b, strict=True)]


def log_lower(n, d):
    """Floor each term of a positive series, in units of 1/SCALE."""
    assert n >= d > 0
    e = 0
    while n >= 2 * d:
        d *= 2
        e += 1

    def series(a, b):
        return sum(2 * SCALE * a**j // (j * b**j) for j in range(1, 24, 2))

    return e * series(1, 3) + series(n - d, n + d)


def binary_lower(a, b, c):
    """Entropy of the 2 by 2 block with rows (a,b),(b,c), after normalization."""
    t = a + c
    u = 1 + isqrt((a - c) ** 2 + 4 * b * b)
    v = t - u
    assert 0 < v <= t
    return Q(
        v * log_lower(2 * t, v) + (2 * t - v) * log_lower(2 * t, 2 * t - v),
        2 * t * SCALE,
    )


def main():
    columns = [factors(i) for i in range(N)]
    slices = [add(outer(v, v), outer(w, w)) for v, w in columns]
    total = list(map(sum, zip(*slices, strict=True)))
    g = dot(total, total)
    m = len(ROWS)
    weights = [dot(total[i : i + m], total[i : i + m]) for i in range(0, m * m, m)]
    assert sum(weights) == g
    # Sum ceilings separately, avoiding a large common denominator.
    cost = sum(1 + (SCALE * w * log_upper(Q(g, w))) // g for w in weights)
    cost = Q(cost, SCALE)
    bonus = gain = Q(0)
    before = [0] * (m * m)
    for i, ((v, w), s) in enumerate(zip(columns, slices, strict=True)):
        a = dot(outer(v, v), total)
        b = dot(outer(v, w), total)
        c = dot(outer(w, w), total)
        p = a + c
        bonus += Q(p, g) * binary_lower(a, b, c)
        # g*A_i(x) = a0 + a1*x - a2*x*x
        a0 = dot(before, total) - dot(before, before)
        a1 = p - 2 * dot(before, s)
        a2 = dot(s, s)
        edge = min(i, N - 1 - i)
        count = 128 if edge == 0 else 32 if edge < 8 else 4
        h = 2 * count
        lower = sum(
            log_lower(g * h * h, a0 * h * h + a1 * k * h - a2 * k * k)
            for k in range(1, h, 2)
        )
        gain += Q(p * lower, g * SCALE * count)
        before = add(before, s)
    goal = log_upper(Q(2938, 1000))
    print("gain >", gain * 10**8 // 1, "/10^8")
    print("bonus >", bonus * 10**8 // 1, "/10^8")
    print("cost <", 1 + cost * 10**8 // 1, "/10^8")
    print("goal <", 1 + goal * 10**8 // 1, "/10^8")
    print("margin >", (gain + bonus - cost - 1 - goal) * 10**8 // 1, "/10^8")
    assert gain + bonus - cost - 1 - goal > Q(8, 100000)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()

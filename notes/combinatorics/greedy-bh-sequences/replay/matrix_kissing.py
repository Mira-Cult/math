"""Exact certificate for the cross-polytope bound in MATRIX_KISSING.md."""

from bisect import bisect_left
from fractions import Fraction as Q
from math import ceil, floor, lcm, prod
from pathlib import Path

N = 16
R = range(N)
D = 10_000
S = 100_000_000
A = Q(14483, 10000)
HALF = Q(3, 50)
STEPS = 150


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def taylor(x, degree):
    value = Q(1)
    for k in range(degree, 0, -1):
        value = 1 + x * value / k
    return value


def read_data():
    lines = Path(__file__).with_name("matrix-kissing.txt").read_text().splitlines()
    p, ell, signs, *rows = [list(map(int, line.split())) for line in lines]
    require(len(p) == len(ell) == len(signs) == N)
    require(min(p) > 0 and max(ell) < 0 and all(abs(s) == 1 for s in signs))
    require([r[0] for r in rows] == [*range(0, 150, 5), 149])
    require(all(len(r) == 1 + N * (N + 1) // 2 for r in rows))
    return p, [Q(x, 10**6) for x in ell], signs, {r[0]: r[1:] for r in rows}


def interpolate(rows, j):
    """Return the integer matrix D U_j."""
    nodes = sorted(rows)
    start = min(max(bisect_left(nodes, j) - 2, 0), len(nodes) - 4)
    knots = nodes[start : start + 4]
    weights = [prod(Q(j - t, k - t) for t in knots if t != k) for k in knots]
    denom = lcm(*(w.denominator for w in weights))
    scales = [int(w * denom) for w in weights]
    entries = zip(*(rows[k] for k in knots), strict=True)
    u = [[0] * N for _ in R]
    for i in R:
        for h in range(i, N):
            value = sum(a * b for a, b in zip(scales, next(entries), strict=True))
            u[i][h] = u[h][i] = (2 * value + denom) // (2 * denom)
    return u


def initial(p, ell, signs, matrices):
    """Round S times L - H(0) down in semidefinite order."""
    g = [[0] * N for _ in R]
    for i in R:
        for h in range(i, N):
            identity = int(i == h)
            z = sum(D * identity - 2 * u[i][h] for u in matrices)
            v = sum(sum(u[i][k] * p[k] * u[h][k] for k in R) for u in matrices)
            c = Q(z, D) + Q(2 * v, D**2 * (p[i] + p[h]))
            entry = ell[i] * identity - 2 * HALF * (1 + signs[i] * signs[h]) * c
            g[i][h] = g[h][i] = (S * entry) // 1 - N * identity
    return g


def polynomial(x):
    """Numerator and denominator for the trace test polynomial at X/S."""
    y = [[int(i == j) for j in R] for i in R]
    denom = 1
    for k in range(53, 0, -1):
        denom *= k * S
        # The factors commute and are symmetric.
        z = [[0] * N for _ in R]
        for i in R:
            for j in range(i, N):
                z[i][j] = z[j][i] = sum(a * b for a, b in zip(x[i], y[j], strict=True))
            z[i][i] += denom
        y = z
    return y, denom


def segment(g, u):
    """Both endpoint traces from the midpoint of one affine segment."""
    require((S * HALF / D).denominator == 1)
    factor = int(S * HALF / D)
    b = [[factor * (3 * D // 2 * (i == j) - 2 * u[i][j]) for j in R] for i in R]
    require(all(sum(map(abs, row)) < S for row in b))
    x = [[g[i][j] + b[i][j] + 17 * S * (i == j) for j in R] for i in R]
    y, denom = polynomial(x)
    center = S * sum(y[i][i] for i in R)
    slope = sum(y[i][j] * b[i][j] for i in R for j in R)
    for i in R:
        for j in R:
            g[i][j] += 2 * b[i][j]
    return Q(center - abs(slope), S * denom)


def main():
    p, ell, signs, rows = read_data()
    neg = taylor(Q(-17), 89)
    require(neg > 0)
    norm = sum(taylor(x, 72) for x in ell)
    tail = 2 * taylor(Q(-17, 2), 66) / (1 - taylor(Q(-1), 16))
    require(taylor(Q(-1), 16) < 1)
    upper = A * norm + tail
    require(upper <= Q(1448944, 10**6))
    matrices = [interpolate(rows, j) for j in range(STEPS)]
    g = initial(p, ell, signs, matrices)
    lower = A * neg * min(segment(g, u) for u in matrices)
    require(lower > 1)
    print(STEPS, ceil(10**9 * upper), floor(10**9 * lower))


if __name__ == "__main__":
    main()

"""Directed rational bounds for AVERAGING.md, using the conditional.py inputs."""

from fractions import Fraction as Q
from math import isqrt, lcm

from conditional import ROWS, N, add, dot, factors, outer
from packing import log_upper

SCALE = 10**18
# Power s=2^(-k), reciprocal of the retained slack, base and first j.
CASES = (
    (7, 2000, "2.914214", 250000),
    (7, 2000, "2.915", 280000),
    (8, 4000, "2.928", 1600000),
    (13, 400000, "2.938", 2500000000),
)


def up(x):
    return Q(1 + (x * SCALE) // 1, SCALE)


def floor_root(x):
    assert x >= 0
    return Q(isqrt((x * SCALE**2) // 1), SCALE)


def power_up(x, k):
    for _ in range(k):
        x = floor_root(x) + Q(1, SCALE)
    return x


def matrix_power_up(a, b, c, k):
    """Loewner upper bound on the k-fold square root of [[a,b],[b,c]]."""
    for _ in range(k):
        r = floor_root(a * c - b * b) + Q(1, SCALE)
        h = floor_root(a + c + 2 * r)
        assert h > 0
        a, b, c = (a + r) / h, b / h, (c + r) / h
    return a, b, c


def decompose(total, g):
    """T = sum_j x_j x_j^t / h_j. Each x_j is integral."""
    m = len(ROWS)
    residual = list(map(Q, total))
    pieces = []
    for j in range(m):
        row = residual[j * m : (j + 1) * m]
        scale = lcm(*(x.denominator for x in row))
        vector = [int(x * scale) for x in row]
        h = vector[j] * scale
        assert h > 0
        block = outer(vector, vector)
        residual = [a - Q(b, h) for a, b in zip(residual, block, strict=True)]
        weight = Q(dot(total, block), h * g)
        pieces.append((vector, h, weight))
    assert not any(residual)
    assert sum(w for _, _, w in pieces) == 1
    return pieces


def inputs():
    columns = [factors(i) for i in range(N)]
    slices = [add(outer(v, v), outer(w, w)) for v, w in columns]
    total = list(map(sum, zip(*slices, strict=True)))
    g = dot(total, total)
    pieces = decompose(total, g)
    states = []
    before = [0] * len(total)
    for i, ((v, w), mat) in enumerate(zip(columns, slices, strict=True)):
        a = dot(outer(v, v), total)
        b = dot(outer(v, w), total)
        c = dot(outer(w, w), total)
        mass = a + c
        small = Q(a, mass), Q(b, mass), Q(c, mass)
        pairs = [(dot(v, x), dot(w, x)) for x, _, _ in pieces]
        d0 = dot(before, total) - dot(before, before)
        d1 = mass - 2 * dot(before, mat)
        d2 = dot(mat, mat)
        edge = min(i, N - 1 - i)
        count = 2048 if edge == 0 else 64 if edge < 8 else 8
        h = 2 * count
        crossings = [
            Q(d0 * h * h + d1 * j * h - d2 * j * j, h * h * g) for j in range(1, h, 2)
        ]
        assert min(crossings) > 0
        states.append((small, pairs, crossings))
        before = add(before, mat)
    return pieces, g, states


def moment_up(data, k):
    pieces, g, states = data
    coeffs = [power_up(1 / w, k) / (g * h) for x, h, w in pieces]
    total = 0
    for small, pairs, crossings in states:
        a, b, c = matrix_power_up(*small, k)
        val = sum(
            up(weight * (a * x * x + 2 * b * x * y + c * y * y))
            for weight, (x, y) in zip(coeffs, pairs, strict=True)
        )
        mean = sum(power_up(z, k) for z in crossings) / len(crossings)
        total += up(val * mean)
    return total


def main():
    data = inputs()
    moments = {k: moment_up(data, k) for k in sorted({row[0] for row in CASES})}
    for k, slack, base, j0 in CASES:
        scale = 2**k
        u = moments[k]
        assert 0 < u < 1
        rate = scale * sum((1 - u) ** j / j for j in range(1, 6))
        mu = rate - 1 - log_upper(Q(base)) - log_upper(Q(slack, slack - 1))
        loss = Q(3, 2) * log_upper(Q(j0)) + (1 + scale) * log_upper(Q(slack))
        margin = mu * j0 - loss
        print(base, j0, "moment <=", u, "margin >", margin * 1000 // 1, "/1000")
        assert margin > 0 and j0 * mu > Q(3, 2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()

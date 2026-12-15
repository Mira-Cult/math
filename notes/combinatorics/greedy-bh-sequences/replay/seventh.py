"""Exact vertex-grid calculation for SEVENTH.md. Python 3.11+."""
from fractions import Fraction
from functools import cache

from sixth import add, formula, negative, positive


Q = (30, 30, 15, 20, 16)
SPECIAL = {1, 5, 11, 15, 21}

# Each key is (alpha, sixth-term slopes). Values are (denominator,
# five witness numerators, top numerator), all in units of h/30.
WITNESSES = {
    (5, (1, 23, 7, 6, 16)): (5, (53, 58, 11, 76, 33), 56),
    (5, (23, 7, 1, 6, 16)): (5, (58, 11, 53, 76, 33), 56),
    (25, (7, 23, 1, 6, 16)): (5, (13, 58, 53, 76, 33), 56),
    (25, (7, 23, 7, 6, 16)): (5, (13, 58, 11, 76, 33), 56),
    (25, (24, 18, 6, 8, 16)): (2, (0, 1, 21, 35, 16), 23),
}


def shift(config, n):
    alpha, x = config
    j, k, l, v, w = n
    return (-30 * j - 15 * l - alpha * v - x[0] * w,
            -30 * k + 15 * l - 5 * v - x[1] * w,
            -15 * l - 5 * v - x[2] * w,
            -20 * v - x[3] * w, -16 * w)


@cache
def translations(config, m):
    """All shifts possibly giving strict coverage in the box."""
    def visit(i, n):
        q = shift(config, n)
        if i < 0:
            if positive(q) < 30 and negative(add(q, tuple(m * x for x in Q))) < 30:
                yield q
            return
        # n[i] is still zero. Require -30 - m*Q[i] <= q[i] - Q[i]*a <= 30.
        low = -((30 - q[i]) // Q[i])
        high = (30 + m * Q[i] + q[i]) // Q[i]
        for a in range(low, high + 1):
            yield from visit(i - 1, n[:i] + (a,) + n[i + 1:])

    return tuple(visit(4, (0,) * 5))


def attain(config):
    b, y, u = WITNESSES[config]
    assert all(0 <= a <= b * z for a, z in zip(y, Q))
    assert 10 * b < u < 30 * b
    for m in (1, 2):
        for q in translations(config, m):
            z = tuple(m * a + b * c for a, c in zip(y, q))
            assert positive(z) + m * u >= 30 * b or negative(z) >= 30 * b


def cost(x, y, m):
    """P(m x + y) with the five entries unrolled."""
    a, b, c, d, e = x
    f, g, h, i, j = y
    a, b, c, d, e = a*m + f, b*m + g, c*m + h, d*m + i, e*m + j
    return ((a if a > 0 else 0) + (b if b > 0 else 0) + (c if c > 0 else 0)
            + (d if d > 0 else 0) + (e if e > 0 else 0))


def cover(low, high, options, budget):
    """Verify an entire integer box. Return the number of nodes."""
    pending = []
    for m, q, opposite, p in options:
        if cost(low, q, m) >= p or cost(high, opposite, -m) >= budget:
            continue
        if cost(high, q, m) < p and cost(low, opposite, -m) < budget:
            return 1
        pending.append((m, q, opposite, p))
    assert low != high, ("uncovered grid point", low)
    i = max(range(5), key=lambda j: high[j] - low[j])
    mid = (high[i] + low[i]) // 2
    left = high[:i] + (mid,) + high[i + 1:]
    right = low[:i] + (mid + 1,) + low[i + 1:]
    return 1 + cover(low, left, pending, budget) + cover(right, high, pending, budget)


def exclude(config, denominator):
    b, _, u = WITNESSES[config]
    # Largest scaled integer top digit strictly below u/b.
    top = (denominator * u - 1) // b
    budget = 30 * denominator
    options = []
    for m in (1, 2):
        for q in translations(config, m):
            scaled = tuple(denominator * a for a in q)
            options.append((m, scaled, tuple(-a for a in scaled), budget - m * top))
    high = tuple(denominator * a for a in Q)
    return cover((0,) * 5, high, options, budget)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    configs = set()
    for r, row in enumerate(formula()):
        key = (25 if r % 2 else 5, tuple(a for a, _ in row[::-1]))
        configs.add(key)
        b, _, u = WITNESSES[key]
        coefficient = Fraction(8, 45) * Fraction(u, 30 * b)
        assert coefficient == Fraction(230 if r in SPECIAL else 224, 3375)
    assert configs == set(WITNESSES)
    for key in sorted(configs):
        attain(key)
        nodes = sum(exclude(key, 2 * d) for d in range(8, 15))
        print(key, nodes, "nodes", flush=True)
    print("Five attained minima and all 35 grid exclusions checked")


if __name__ == "__main__":
    main()

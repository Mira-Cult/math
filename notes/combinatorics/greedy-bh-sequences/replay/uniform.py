"""Directed rational verification of the compact rectangle in UNIFORM.md."""

from fractions import Fraction as Q
from functools import lru_cache

HALF = Q(1, 2)
BETAS = (1, Q(17, 20), Q(9, 10), Q(3, 4), Q(3, 5))
LIMIT = Q(313, 2000)
SCALE = 10**15
STEPS = 24


def ceil_div(a, b):
    return (a + b - 1) // b


@lru_cache(None)
def log_lower(a):
    """Lower bound on log((1+a)/(1-a)), for 0 < a < 1."""
    return sum(2 * a**i / i for i in range(1, 22, 2))


@lru_cache(None)
def power(a, exponent):
    """Upper bound on ((1-a)/(1+a))**exponent."""
    assert exponent >= 0
    w = exponent * log_lower(a) / (2**STEPS)
    # exp(-2^STEPS w) <= (1+w)^(-2^STEPS). Round up at each step.
    x = ceil_div(SCALE * w.denominator, w.numerator + w.denominator)
    for _ in range(STEPS):
        x = ceil_div(x * x, SCALE)
    return Q(x, SCALE)


def bound(a, b, p, top, beta):
    """Over r in [a,b], and p' in [p,top]. None means inconclusive."""
    q = (1 - a) / (1 + a)
    y = min(1, b * top)
    if beta * y == 1:
        return None

    # The multiplier series
    s = power(a, 1 - beta + beta * p / a)
    c = b * (1 + 2 * q * q / (1 + q)) / (1 - power(a, beta))
    result = top * s * (1 + c * s / (1 - s))

    # The product beyond the first two terms
    for i in range(2, 7):
        v = beta * min(1, top * b**i)
        result /= 1 - v * v
    tail = (beta * top * b**7)**2 / (1 - b * b)
    assert tail < 1
    result /= 1 - tail

    z = power(a, 1 - y)
    u = power(a, 1 + y)
    if beta == 1:
        moment = (1 - q)**2 / ((1 - z) * (1 - u))
        g = b + (moment - b) * (1 + power(a, min(y, 1 - y))) / 2
    else:
        t = power(a, (1 - beta) * y)
        assert t < 1 and q <= z <= 1
        # Maximize a geometric factor times a positive concave sequence.
        h = 1 / (1 - u) + q / (1 - q)
        step = (z - q) / (1 - q)
        weight = b
        g = 0
        while weight * h > g:
            g = weight * h
            h += step
            step *= z
            weight *= t
    return result * max(1, g)


def cover(a, b, p, top, depth=0):
    for beta in BETAS:
        upper = bound(a, b, p, top, beta)
        if upper is not None and upper < LIMIT:
            return 1, upper
    assert depth < 50
    if 4 * (b - a) * p > top - p:
        c = HALF * (a + b)
        left = cover(a, c, p, top, depth + 1)
        right = cover(c, b, p, top, depth + 1)
    else:
        c = HALF * (p + top)
        left = cover(a, b, p, c, depth + 1)
        right = cover(a, b, c, top, depth + 1)
    return left[0] + right[0], max(left[1], right[1])


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    leaves, largest = cover(Q(1, 10), Q(31, 50), Q(1), Q(10))
    print(leaves, ceil_div(10**9 * largest.numerator, largest.denominator))


if __name__ == "__main__":
    main()

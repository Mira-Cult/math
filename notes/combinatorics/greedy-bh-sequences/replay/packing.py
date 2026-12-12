"""Rational bounds for PACKING.md. No external packages or generated files."""

from fractions import Fraction as Q
from itertools import pairwise
from math import isqrt


def product(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    c[i + j] += x * y
    return c


def integrand(s):
    """D as a polynomial in v=2t-1, using the ordinary Legendre recurrence."""
    previous, current = [Q(1)], [Q(0), Q(1)]
    d = [Q(0)] * (2 * len(s) + 1)
    for i, delta in enumerate(s, 1):
        derivative = [j * c for j, c in enumerate(current) if j]
        square = product(derivative, derivative)
        weight = delta * (2 * i + 1) / (i * (i + 1)) ** 2
        for j, c in enumerate(square):
            d[j] += weight * c
            d[j + 2] -= weight * c
        nxt = [Q(0)] + [(2 * i + 1) * c / (i + 1) for c in current]
        for j, c in enumerate(previous):
            nxt[j] -= i * c / (i + 1)
        previous, current = current, nxt
    return d


def integral_lower(s):
    d = integrand(s)
    power = [Q(1)]
    bound = 0
    for k in range(1, 9):
        power = product(power, d)
        bound += sum(c / (j + 1) for j, c in enumerate(power) if j % 2 == 0) / k
    return bound


def small_log_upper(x):
    assert 1 <= x <= 2
    u = (x - 1) / (x + 1)
    return 2 * (sum(u**j / j for j in range(1, 26, 2)) + u**27 / (27 * (1 - u * u)))


def log_upper(x):
    assert x >= 1
    n = 0
    while x >= 2:
        x /= 2
        n += 1
    return n * small_log_upper(Q(2)) + small_log_upper(x)


def cost_upper(s):
    scale = 10**12
    x = scale**2 / (1 - s * s)
    root_hi = Q(1 + isqrt(x.numerator // x.denominator), scale)
    a = (root_hi - 1) / 2
    assert 0 < a <= 1
    return (1 + a) * log_upper(1 + a) + a * log_upper(1 / a)


def main():
    s = [Q(v, 10000) for v in (2743, 528, 209, 110, 67, 44, 31, 23, 18, 14)]
    assert 1 > s[0] and s[-1] > 0
    assert all(x >= y for x, y in pairwise(s))
    gain = integral_lower(s)
    cost = sum(map(cost_upper, s))
    goal = log_upper(Q(2879, 1000))
    print("gain >", gain * 10**8 // 1, "/10^8")
    print("cost <", 1 + cost * 10**8 // 1, "/10^8")
    print("goal <", 1 + goal * 10**8 // 1, "/10^8")
    assert 1 + gain - cost - goal > Q(1, 100000)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()

"""Exact lower bounds on the spectral functional in SPECTRAL.md.

Polynomials in increasing powers of t. The only non-polynomial estimates
use packing.py's rational upper approximation to ln(x) for x >= 1.
"""

from fractions import Fraction as Q
from math import comb

from packing import log_upper, product


def add(a, b, scale=1):
    c = list(a) + [Q(0)] * max(0, len(b) - len(a))
    for i, v in enumerate(b):
        c[i] += v * scale
    return c


def primitive(a):
    return [Q(0)] + [v / (j + 1) for j, v in enumerate(a)]


def average(a):
    return sum(primitive(a))


def legendre(i):
    return [Q((-1) ** (i - j) * comb(i, j) * comb(i + j, j)) for j in range(i + 1)]


def orthogonal(m, corrections):
    out = []
    norms = []
    for i in range(m):
        f = legendre(i)
        for j, c in enumerate(corrections.get(i, ()), 1):
            f = add(f, legendre(i + 2 * j), Q(c, 100))
        for g, n in zip(out, norms, strict=True):
            f = add(f, g, -average(product(f, g)) / n)
        assert all(average(product(f, g)) == 0 for g in out)
        n = average(product(f, f))
        assert n > 0
        out.append(f)
        norms.append(n)
    return out, norms


def polynomial_data(weights, corrections):
    """Return the probability density p, A/(t(1-t)), and the eigenvalues."""
    f, norms = orthogonal(len(weights), corrections)
    z = sum(c * c for c in weights)
    lam = [Q(c * c, z) for c in weights]
    p = []
    a = []
    for i, w in enumerate(weights):
        p = add(p, product(f[i], f[i]), lam[i] / norms[i])
        for j, v in enumerate(weights):
            part = primitive(product(f[i], f[j]))
            rest = add([sum(part)], part, -1)
            a = add(a, product(part, rest), Q(w * v, z) / (norms[i] * norms[j]))
    assert average(p) == 1 and a[0] == sum(a) == 0
    c = []
    t = 0
    for x in a[1:-1]:
        t += x
        c.append(t)
    assert product([Q(0), Q(1), Q(-1)], c) == a
    return p, c, lam


def certificate(weights, corrections, terms, target):
    p, c, lam = polynomial_data(weights, corrections)
    # Symmetry lets us combine the two endpoint logarithms.
    assert all(
        sum((-1) ** i * comb(j, i) * p[j] for j in range(i, len(p))) == v
        for i, v in enumerate(p)
    )
    lower = 2 * sum(v / (i + 1) ** 2 for i, v in enumerate(p))
    power = p
    one_minus_c = add([Q(1)], c, -1)
    assert terms % 2 == 1
    for k in range(1, terms + 1):
        power = product(power, one_minus_c)
        lower += average(power) / k
    cost = sum(v * log_upper(1 / v) for v in lam)
    threshold = log_upper(target)
    scale = 10**8
    print(len(weights), "modes, units of 1/10^8")
    print("integral >", lower * scale // 1)
    print("cost <", 1 + cost * scale // 1)
    print("log target <", 1 + threshold * scale // 1)
    print("margin >", (lower - cost - 1 - threshold) * scale // 1)
    assert lower - cost - 1 - threshold > Q(1, 100000)


def main():
    certificate((100, 21, 6, 2), {}, 5, Q("2.917"))
    certificate(
        (972, 222, 72, 31, 16, 9, 6, 4),
        {0: (-26, -7), 1: (-15, -5), 2: (-7, -3), 3: (-3,)},
        9,
        Q("2.928"),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()

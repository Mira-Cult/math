"""Exact Bernstein bounds on the two kernels in SPECTRAL.md."""

from fractions import Fraction as Q
from math import comb

from spectral import orthogonal, polynomial_data


def bernstein(poly, degree=32):
    """Expand a polynomial given in ascending powers on [0,1]."""
    assert len(poly) <= degree + 1
    return [
        sum(c * comb(j, k) / comb(degree, k) for k, c in enumerate(poly[: j + 1]))
        for j in range(degree + 1)
    ]


def check(weights, corrections, slope):
    p, c, lam = polynomial_data(weights, corrections)
    assert min(lam) > Q("0.00001")
    assert all(Q("0.54") < x < Q("1.2") for x in bernstein(p))
    assert min(bernstein(c)) > Q("0.45")
    # Bernstein coefficients of the two factors in the first partial.
    f, norms = orthogonal(len(weights), corrections)
    values = [bernstein(g) for g in f]
    derivs = [bernstein([j * x for j, x in enumerate(g) if j]) for g in f]
    z = sum(w * w for w in weights)
    for u in zip(*derivs, strict=True):
        for v in zip(*values, strict=True):
            a = sum(w * x * y / n for w, x, y, n in zip(weights, u, v, norms, strict=True))
            assert a * a < z * slope**2
    print(len(weights), "modes: marginal, crossing and slope bounds passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check((100, 21, 6, 2), {}, 5)
    check(
        (972, 222, 72, 31, 16, 9, 6, 4),
        {0: (-26, -7), 1: (-15, -5), 2: (-7, -3), 3: (-3,)},
        14,
    )

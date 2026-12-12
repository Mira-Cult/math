"""Verify the two feasible eleventh-term points in ELEVENTH_BOUND.md."""
from fractions import Fraction
from math import comb, factorial

from exact_eighth import SL
from exact_ninth import SLOPES
from seventh import WITNESSES, shift
from tenth import VECTORS


def basis(i):
    config = sorted(WITNESSES)[i]
    b, y, u = WITNESSES[config]
    d, w = SL[i]
    a, x = SLOPES[i]
    f, v = VECTORS[i]
    assert f % a == f % b == f % d == 0
    columns = []
    for j in range(5):
        col = shift(config, tuple(int(j == k) for k in range(5)))
        columns.append(tuple(f*t for t in col) + (0, 0, 0, 0))
    columns.append(tuple(-(f//b)*t for t in y + (u, 0, 0, 0)))
    columns.append(tuple(-(f//d)*t for t in w + (0, 0)))
    columns.append(tuple(-(f//a)*t for t in x + (0,)))
    columns.append(tuple(-t for t in v))
    return 30*f, columns


def verify(i, point, top):
    h, columns = basis(i)
    assert len(point) == len(columns) == 9
    assert all(0 <= t <= -columns[j][j] for j, t in enumerate(point))
    assert 3*top < h < 4*top

    def exclude(j, z, p, q):
        assert j >= 0  # A strict violation would reach j = -1.
        col = columns[j]
        side = -col[j]
        assert side > 0
        first = (z[j] - p + side - 1) // side
        last = (z[j] + q) // side
        for n in range(first, last + 1):
            r = tuple(t + n*s for t, s in zip(z, col, strict=True))
            exclude(j-1, r, p - max(0, r[j]), q - max(0, -r[j]))

    for m in (1, 2, 3):
        exclude(8, tuple(m*t for t in point), h - m*top - 1, h - 1)
    return Fraction(top, h)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    t = Fraction(sum(comb(9, i)*comb(10, i)*2**i for i in range(10)),
                 2**10 * factorial(10))
    assert t == Fraction(73721, 82575360)
    ordinary = verify(0, (3291, 15281, 0, 10500, 6947, 3863, 8337, 9390, 5564), 11348)
    special = verify(4, (9527, 10125, 5317, 38703, 41601, 7762, 21465, 9765, 23805), 53530)
    assert Fraction(1075251541, 379687500000) * ordinary < t
    assert Fraction(239289886507, 88573500000000) * special < t
    print("Both eleventh-term coefficient bounds are strictly below", t)

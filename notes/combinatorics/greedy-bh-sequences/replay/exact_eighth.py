"""Exact eventual eighth term. See EXACT_EIGHTH.md."""
import argparse
from fractions import Fraction
from math import factorial, gcd

from exact_seventh import (ceil_div, configuration, constant, constituents,
                           last_bounds, places, row_at)
from seventh import Q, SPECIAL, WITNESSES, shift
from sixth import dot, formula, negative, positive


# Denominator and seven slopes in units of h/30.
SL = (
    (10, (139, 251, 61, 100, 40, 43, 117)),
    (10, (251, 61, 139, 100, 40, 43, 117)),
    (10, (149, 251, 139, 100, 40, 43, 117)),
    (10, (149, 251, 61, 100, 40, 43, 117)),
    (20, (211, 221, 282, 244, 265, 142, 212)),
)
EXTRA = {23, 58, 73, 88, 103, 109, 173, 208, 223, 238, 253}


def read_points(path):
    """Uncovered singletons from eighth.cpp --points, in row order."""
    points = [set() for _ in SL]
    with open(path, encoding="utf-8") as source:
        for line in source:
            i, d, *v = map(int, line.split())
            assert 1 <= i <= 5 and len(v) == 7
            assert d in {SL[i-1][0] * j for j in range(8, 15)}
            assert v[6] * SL[i-1][0] == d * SL[i-1][1][6]
            e = gcd(d, *v)
            points[i-1].add((d // e, tuple(x // e for x in v)))
    assert list(map(len, points)) == [129] * 4 + [577]
    return points


def tight(config, d, point):
    """All tight carries and their unique signed subset rows."""
    b, y, u = WITNESSES[config]
    assert d % b == 0
    diagonal = tuple(d * q for q in Q) + (d * u // b,)

    def visit(m, i, n):
        q = shift(config, n[:5]) + (0,)
        z = tuple(m * x + d * a - (d // b) * n[5] * t
                  for x, a, t in zip(point[:6], q, y + (u,), strict=True))
        if i >= 0:
            low = -((30 * d - z[i]) // diagonal[i])
            high = (30 * d + z[i]) // diagonal[i]
            for v in range(low, high + 1):
                yield from visit(m, i-1, n[:i] + (v,) + n[i+1:])
            return
        p, a = positive(z) + m * point[6], negative(z)
        if p > 30 * d or a > 30 * d:
            return
        assert all(z) and ((p == 30 * d) != (a == 30 * d))
        if p == 30 * d:
            row = tuple(int(x > 0) for x in z) + (1,)
        else:
            row = tuple(-int(x < 0) for x in z) + (0,)
        yield row, m, n

    for m in (1, 2):
        yield from visit(m, 5, (0,) * 6)


def select(config, points, expected):
    delta = ((0, 0, 0, 0, 1, -1, 0) if expected[0] == 10
             else (1, 1, 0, 0, -1, 0, 0))
    result = []
    for d, point in sorted(points):
        branch = list(tight(config, d, point))
        if any(dot(a, delta) < 0 for a, _, _ in branch):
            result.append((d, point, branch))
    assert len(result) == 1 and result[0][:2] == expected
    return result[0][2]


def seventh(h, prev):
    _, s, _, (x, y) = row_at(h, prev)
    return tuple(a * s + b for a, b in zip(x, y))


def offsets(branch, r, table, prev):
    rows = []
    for a, m, n in branch:
        correction = tuple(x - n[5] * y for x, y in
                           zip(constant(n[:5], r, table), seventh(r, prev))) + (n[5],)
        rhs = r + 1 - (0 if a[6] else m) - dot(a, correction)
        rows.append((a, ceil_div(rhs, m)))
    tail = ()
    for j in range(6, -1, -1):
        bounds = last_bounds(rows, j, tail)
        value = max(ceil_div(b, a[0]) for a, b in bounds if a[0] > 0)
        tail = (value,) + tail
    assert all(dot(a, tail) >= b for a, b in rows)
    return tail


def eighth(points, table, prev):
    result = {}
    for config, ps, (d, v) in zip(sorted(WITNESSES), points, SL, strict=True):
        branch = select(config, ps, (d, v))
        for r in range(30 * d):
            if configuration(r, table) == config:
                result[30 * d, r] = v, offsets(branch, r, table, prev)
    assert len(result) == 350
    return result


def value(h, result, table, prev):
    p = 600 if h % 30 in SPECIAL else 300
    s, r = divmod(h, p)
    v, a = result[p, r]
    g = places(h, table)
    g += (dot(seventh(h, prev), g),)
    return dot(tuple(x * s + y for x, y in zip(v, a)), g)


def terms(r, result, table, prev):
    """Top two coefficients by sixth differences with step 600."""
    row = [value(r + 600 * s, result, table, prev) for s in range(1, 9)]
    for _ in range(6):
        row = [v - u for u, v in zip(row, row[1:])]
    c = Fraction(row[1] - row[0], factorial(7) * 600**7)
    e = Fraction(row[0], factorial(6) * 600**6) - 7 * (r + 2400) * c
    return c, e


def consequences(result, table, prev):
    first = [terms(r, result, table, prev) for r in range(600)]
    gaps = []
    for r, (a, b) in enumerate(first):
        assert a == (Fraction(1219, 50625) if r % 30 in SPECIAL
                     else Fraction(728, 28125))
        c, e = first[(r+1) % 600]
        lead = c - a
        if not lead:
            lead = 7 * c + e - b
            gaps.append(abs(lead))
        assert lead and (lead < 0) == ((r+1) % 30 in SPECIAL or r % 300 in EXTRA)
    assert len(gaps) == 400 and min(gaps) == Fraction(539, 84375)
    assert [675000 * first[r][1] for r in (0, 120, 200)] == [224413, 287533, 242197]
    x, y = result[600, 1]
    z, w = result[600, 301]
    assert x == z and tuple(2*(c-b)-a for a, b, c in zip(x, y, w)) == (
        -1, -1, 0, 0, 1, 0, 0)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("points", help="standard output of eighth.cpp --points")
    parser.add_argument("--table", action="store_true")
    args = parser.parse_args()
    points = read_points(args.points)
    table = formula()
    prev = constituents(table)
    result = eighth(points, table, prev)
    consequences(result, table, prev)
    print("350 affine rows, least period 600, all adjacent signs checked")
    if args.table:
        print("period residue   seven slopes   seven intercepts")
        for (p, r), (x, y) in sorted(result.items()):
            print(p, r, *x, *y)


if __name__ == "__main__":
    main()

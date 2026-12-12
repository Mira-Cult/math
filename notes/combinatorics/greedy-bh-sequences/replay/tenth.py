"""Exact finite arithmetic for TENTH.md, after the C++ localization."""
import argparse
from fractions import Fraction
from math import comb, factorial

from exact_eighth import EXTRA, SL, eighth, read_points, seventh, terms
from exact_ninth import (SLOPES, eighth_digits, integer_solver, ninth,
                         scaled_inverse)
from exact_seventh import configuration, constant, constituents
from seventh import SPECIAL, WITNESSES, shift
from sixth import dot, formula


VECTORS = (
    (1200, (75, 23805, 9607, 2420, 8462, 10975, 10540, 4959, 12719)),
    (1200, (23805, 9607, 75, 2420, 8462, 10975, 10540, 4959, 12719)),
    (1200, (24438, 23805, 75, 2420, 8462, 10975, 10540, 4959, 12719)),
    (1200, (24438, 23805, 9607, 2420, 8462, 10975, 10540, 4959, 12719)),
    (5400, (140577, 73871, 43134, 8059, 15893, 39659, 21260, 31759, 47611)),
)
ADDITIONAL = {2394, 2694, 2844, 5394, 5694, 8394, 11394, 24144,
              27144, 29844, 30144, 32694, 32844, 33144, 35694, 35844}


def tight(i, f, v):
    """At the proposed point, enumerate all carries with neither cost above 30."""
    config = sorted(WITNESSES)[i]
    b, y, u = WITNESSES[config]
    d, w = SL[i]
    a, x = SLOPES[i]
    assert f % a == f % b == f % d == 0
    cols = []
    for j in range(5):
        col = shift(config, tuple(int(j == k) for k in range(5)))
        cols.append(tuple(f*t for t in col) + (0, 0, 0))
    cols.append(tuple(-(f//b)*t for t in y + (u, 0, 0)))
    cols.append(tuple(-(f//d)*t for t in w + (0,)))
    cols.append(tuple(-(f//a)*t for t in x))
    assert all(0 < v[j] < -cols[j][j] for j in range(8))

    def visit(j, n, z, p, q):
        if j < 0:
            assert (p == 0) != (q == 0)
            assert max(p, q) > 8*f//100
            assert min(map(abs, z)) > f//100
            if p == 0:
                row = tuple(int(t > 0) for t in z) + (1,)
            else:
                row = tuple(-int(t < 0) for t in z) + (0,)
            yield row, n
            return
        col = cols[j]
        lo = -((p - z[j]) // -col[j])
        hi = (q + z[j]) // -col[j]
        for k in range(lo, hi+1):
            t = tuple(h + k*g for h, g in zip(z, col))
            yield from visit(j-1, (k,) + n, t,
                             p - max(0, t[j]), q - max(0, -t[j]))

    for m in range(1, (30*f)//v[8] + 1):
        for row, n in visit(7, (), tuple(m*t for t in v[:8]), 30*f - m*v[8], 30*f):
            assert m == 1
            yield row, n


def verify_permutations():
    """Completed vectors in rows 2 through 4 are permuted row 1 modulo 30."""
    for data in (SLOPES, VECTORS):
        a, ref = data[0]
        x = (-sum(ref),) + ref
        for i, perm in enumerate(((0, 2, 3, 1), (3, 0, 2, 1), (1, 0, 2, 3)), 1):
            d, v = data[i]
            z = (-sum(v),) + v
            assert d == a and z[4:] == x[4:]
            assert all((z[j] - x[k]) % (30*a) == 0 for j, k in enumerate(perm))


def rhs(rows, r, table, prev7, prev8, prev9):
    p = 10800 if r % 30 in SPECIAL else 3000
    s, t = divmod(r, p)
    v, y = prev9[p, t]
    digits = (seventh(r, prev7), eighth_digits(r, prev8),
              tuple(s*x + z for x, z in zip(v, y)))
    result = []
    for row, n in rows:
        z = constant(n[:5], r, table)
        for k, part in zip(n[5:], digits, strict=True):
            z = tuple(x - k*y for x, y in zip(z, part, strict=True)) + (k,)
        result.append(r + row[8] - dot(row, z))
    return result


def tenth(table, prev7, prev8, prev9):
    verify_permutations()
    result = {}
    for i, config in enumerate(sorted(WITNESSES)):
        f, v = VECTORS[i]
        rows = list(tight(i, f, v))
        assert len(rows) == 9
        matrix = [row for row, _ in rows]
        e, columns = scaled_inverse(matrix)
        assert e == (12 if i < 4 else 30)
        assert all(col[-1] > 0 for col in columns)
        solve = integer_solver(matrix, e, columns)
        for r in range(30*f):
            if configuration(r, table) == config:
                result[30*f, r] = v, solve(rhs(rows, r, table, prev7, prev8, prev9))
    assert len(result) == 57000
    return result


def signs(result, table, prev7, prev8, prev9):
    eighth_pairs = [terms(r, prev8, table, prev7) for r in range(600)]

    def extend(period, r, data, preceding, lower):
        v, y = data[period, r]
        c, e = preceding
        slope = Fraction(v[-1], period)
        return (slope*c, slope*e + (y[-1] - r*slope)*c + Fraction(v[-2], period)*lower)

    def pair(r):
        pair9 = extend(3000, r % 3000, prev9, eighth_pairs[r % 600], Fraction(224, 3375))
        return extend(36000, r, result, pair9, Fraction(728, 28125))

    gaps = []
    for r in range(36000):
        if r % 30 in SPECIAL or (r+1) % 30 in SPECIAL:
            continue
        a, b = pair(r)
        c, e = pair((r+1) % 36000)
        assert a == c == Fraction(1075251541, 379687500000)
        gap = 9*c + e - b
        assert gap and (gap < 0) == (r in ADDITIONAL)
        gaps.append(abs(gap))
    assert len(gaps) == 24000 and min(gaps) == Fraction(2489904319, 1518750000000)
    assert len(ADDITIONAL) == 16 and all(r % 30 == 24 and r % 300 not in EXTRA
                                         for r in ADDITIONAL)


def compare():
    bounds = [(Fraction(728, 28125), Fraction(1219, 50625)),
              (Fraction(84539, 10546875), Fraction(5025937, 546750000)),
              (Fraction(1075251541, 379687500000), Fraction(239289886507, 88573500000000))]
    for j, values in enumerate(bounds, 7):
        t = Fraction(sum(comb(j-1, i)*comb(j, i)*2**i for i in range(j)),
                     2**j * factorial(j))
        assert max(values) < t
    for i in (0, 4):
        f, v = VECTORS[i]
        assert bounds[1][i//4]*Fraction(v[-1], 30*f) == bounds[2][i//4]


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("points", help="standard output of eighth.cpp --points")
    parser.add_argument("--table", action="store_true")
    args = parser.parse_args()
    table = formula()
    prev7 = constituents(table)
    prev8 = eighth(read_points(args.points), table, prev7)
    prev9 = ninth(table, prev7, prev8)
    result = tenth(table, prev7, prev8, prev9)
    signs(result, table, prev7, prev8, prev9)
    compare()
    print("57000 affine rows, 24000 equal-leading signs, three printed bounds checked")
    if args.table:
        print("period residue   nine slopes   nine intercepts")
        for (p, r), (x, y) in sorted(result.items()):
            print(p, r, *x, *y)


if __name__ == "__main__":
    main()

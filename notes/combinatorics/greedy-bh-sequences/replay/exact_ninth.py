"""Selection, integral offsets and eventual signs for EXACT_NINTH.md."""
import argparse
from fractions import Fraction
from math import lcm

from exact_eighth import SL, eighth, read_points, seventh, terms
from exact_seventh import ceil_div, configuration, constant, constituents
from seventh import Q, SPECIAL, WITNESSES, shift
from sixth import add, dot, formula, negative, positive


SLOPES = (
    (100, (1322, 2798, 1357, 35, 1133, 733, 472, 929)),
    (100, (2798, 1357, 1322, 35, 1133, 733, 472, 929)),
    (100, (221, 2798, 1322, 35, 1133, 733, 472, 929)),
    (100, (221, 2798, 1357, 35, 1133, 733, 472, 929)),
    (360, (4696, 9818, 1930, 3486, 2193, 1576, 1981, 4123)),
)
DIRECTION = (0, -1, 0, -1, 0, 1, 0, 0)
ZERO = (0,) * 8


def constraints(i, scale, low, high, top):
    """All possibly active carries, with their single possible row."""
    config = sorted(WITNESSES)[i]
    b, y, u = WITNESSES[config]
    d, v = SL[i]
    assert scale % b == scale % d == 0
    bounds = tuple(scale*x for x in Q) + (scale*u//b, scale*v[-1]//d)
    assert all(0 < a <= z < t for a, z, t in zip(low, high, bounds, strict=True))
    h = 30 * scale

    def visit(m, j, n):
        raw = shift(config, n[:5]) + (0, 0)
        q = tuple(scale*x - (scale//b)*n[5]*t - (scale//d)*n[6]*w
                  for x, t, w in zip(raw, y + (u, 0), v, strict=True))
        lo = tuple(m*x + a for x, a in zip(low, q))
        hi = tuple(m*x + a for x, a in zip(high, q))
        if j >= 0:
            first = -((h - m*top - lo[j]) // bounds[j])
            last = (h + hi[j]) // bounds[j]
            for value in range(first, last+1):
                yield from visit(m, j-1, n[:j] + (value,) + n[j+1:])
            return
        if positive(lo) + m*top > h or negative(hi) > h:
            return
        assert all(a*b > 0 for a, b in zip(lo, hi))
        plus, minus = positive(hi) + m*top >= h, negative(lo) >= h
        assert plus != minus
        if plus:
            row = tuple(int(x > 0) for x in lo) + (1,)
        else:
            row = tuple(-int(x < 0) for x in lo) + (0,)
        yield row, m, n, q + (0,)

    assert h % top  # Excludes a multiplier hitting the budget exactly at the top.
    for m in range(1, h//top + 1):
        yield from visit(m, 6, (0,) * 7)


def local(i):
    """Check the two continuous neighborhoods from ninth.cpp --local."""
    a, v = SLOPES[i]
    old = add(v, tuple(2*x for x in DIRECTION)) if i == 0 else v
    d = 1800
    x = tuple(t*(d//a) for t in v)
    y = tuple(t*(d//a) for t in old)
    lo = tuple(min(s, t) - d//200 for s, t in zip(x[:7], y[:7]))
    hi = tuple(max(s, t) + d//200 for s, t in zip(x[:7], y[:7]))
    rows = list(constraints(i, d, lo, hi, x[7]))
    assert len(rows) == (9 if i == 0 else 8)
    for row, m, _, q in rows:
        for endpoint in (x, y):
            assert m*dot(row, endpoint) + dot(row, q) >= 30*d


def selected(i):
    a, v = SLOPES[i]
    if i < 4:
        perm = ((0, 1, 2, 3), (0, 2, 3, 1), (3, 0, 2, 1), (1, 0, 2, 3))[i]
        ref = SLOPES[0][1]
        x, z = (-sum(ref),) + ref, (-sum(v),) + v
        assert all((x[j]-z[k]) % (30*a) == 0 for k, j in enumerate(perm))
        assert x[4:] == z[4:]
    rows = []
    for row, m, n, q in constraints(i, a, v[:7], v[:7], v[7]):
        assert m*dot(row, v) + dot(row, q) == 30*a
        rows.append((row, m, n))
    assert len(rows) == 8
    return rows


def scaled_inverse(matrix):
    size = len(matrix)
    assert all(len(row) == size for row in matrix)
    rows = [list(map(Fraction, row)) + [int(i == j) for j in range(size)]
            for i, row in enumerate(matrix)]
    for j in range(size):
        i = next(i for i in range(j, size) if rows[i][j])
        rows[j], rows[i] = rows[i], rows[j]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i in range(size):
            if i != j:
                rows[i] = [x - rows[i][j]*y for x, y in zip(rows[i], rows[j])]
    e = lcm(*(x.denominator for row in rows for x in row[size:]))
    columns = tuple(tuple(int(e*x) for x in col) for col in list(zip(*rows))[size:])
    for j, col in enumerate(columns):
        assert all(dot(row, col) == e*int(i == j) for i, row in enumerate(matrix))
    return e, columns


def solver(i, matrix):
    e, columns = scaled_inverse(matrix)
    assert e == (5 if i < 4 else 18)
    assert all(v[::-1] > ZERO for v in columns)
    if i == 0:
        assert [v for v in columns if v[-1] == 0] == [tuple(e*x for x in DIRECTION)]
    if i == 4:
        assert all(v[-1] > 0 for v in columns)

    return integer_solver(matrix, e, columns)


def integer_solver(matrix, e, columns):
    # Least reverse-lexicographic sums of columns, grouped by residue.
    zero = (0,) * len(matrix)
    best = {zero: zero}
    for _ in range(e + 1):
        new = best.copy()
        for value in best.values():
            for col in columns:
                z = add(value, col)
                residue = tuple(x % e for x in z)
                if residue not in new or z[::-1] < new[residue][::-1]:
                    new[residue] = z
        if best == new:
            break
        best = new
    else:
        raise AssertionError("Residue table did not close")
    assert len(best) == e

    def solve(rhs):
        v = tuple(dot(row, rhs) for row in zip(*columns))
        correction = best[tuple(-x % e for x in v)]
        ans = tuple((x+y)//e for x, y in zip(v, correction))
        assert all(dot(row, ans) >= b for row, b in zip(matrix, rhs))
        return ans

    return solve


def eighth_digits(h, prev):
    p = 600 if h % 30 in SPECIAL else 300
    s, r = divmod(h, p)
    v, y = prev[p, r]
    return tuple(s*x + a for x, a in zip(v, y))


def rhs(rows, r, table, seventh_rows, eighth_rows):
    result = []
    for a, m, n in rows:
        z = tuple(x - n[5]*y for x, y in
                  zip(constant(n[:5], r, table), seventh(r, seventh_rows))) + (n[5],)
        z = tuple(x - n[6]*y for x, y in zip(z, eighth_digits(r, eighth_rows))) + (n[6],)
        result.append(ceil_div(r + 1 - (0 if a[7] else m) - dot(a, z), m))
    return result


def ninth(table, seventh_rows, eighth_rows):
    result = {}
    local(0)
    local(4)
    for i, config in enumerate(sorted(WITNESSES)):
        a, v = SLOPES[i]
        rows = selected(i)
        solve = solver(i, [row for row, _, _ in rows])
        for r in range(30*a):
            if configuration(r, table) == config:
                y = solve(rhs(rows, r, table, seventh_rows, eighth_rows))
                result[30*a, r] = v, y
    assert len(result) == 4300
    return result


def signs(result, table, seventh_rows, eighth_rows):
    prev = [terms(r, eighth_rows, table, seventh_rows) for r in range(600)]

    def pair(r):
        v, y = result[3000, r]
        c, e = prev[r % 600]
        slope = Fraction(v[7], 3000)
        return (slope*c, slope*e + (y[7] - slope*r)*c +
                Fraction(v[6], 3000)*Fraction(224, 3375))

    gaps = []
    for r in range(3000):
        if r % 30 in SPECIAL or (r+1) % 30 in SPECIAL:
            continue
        a, b = pair(r)
        c, e = pair((r+1) % 3000)
        assert c == a
        gaps.append(8*c + e - b)
    assert len(gaps) == 2000 and min(gaps) == Fraction(532868, 31640625)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("points", help="standard output of eighth.cpp --points")
    parser.add_argument("--table", action="store_true")
    args = parser.parse_args()
    table = formula()
    seventh_rows = constituents(table)
    eighth_rows = eighth(read_points(args.points), table, seventh_rows)
    result = ninth(table, seventh_rows, eighth_rows)
    signs(result, table, seventh_rows, eighth_rows)
    print("4300 affine rows and 2000 equal-leading adjacent signs checked")
    if args.table:
        print("period residue   eight slopes   eight intercepts")
        for (p, r), (x, y) in sorted(result.items()):
            print(p, r, *x, *y)


if __name__ == "__main__":
    main()

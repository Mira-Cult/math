"""Exact eventual seventh-term constituents. See EXACT_SEVENTH.md."""
import argparse
from fractions import Fraction
from itertools import product
from math import gcd, lcm

from seventh import Q, SPECIAL, WITNESSES, cost, shift, translations
from sixth import add, correction, dot, expand, fifth_digits, formula, negative, positive


def configuration(r, table):
    return (25 if r % 2 else 5, tuple(a for a, _ in table[r % 30][::-1]))


def survivors(low, high, options, budget):
    """All integer points passing the leading tests on this grid."""
    pending = []
    for m, q, opposite, p in options:
        if cost(low, q, m) >= p or cost(high, opposite, -m) >= budget:
            continue
        if cost(high, q, m) < p and cost(low, opposite, -m) < budget:
            return
        pending.append((m, q, opposite, p))
    if low == high:
        yield low
        return
    i = max(range(5), key=lambda j: high[j] - low[j])
    mid = (high[i] + low[i]) // 2
    left = high[:i] + (mid,) + high[i + 1:]
    right = low[:i] + (mid + 1,) + low[i + 1:]
    yield from survivors(low, left, pending, budget)
    yield from survivors(right, high, pending, budget)


def grid_points(config):
    b, _, u = WITNESSES[config]
    points = set()
    for det in (4, 5, 6):
        d = lcm(b, 2) * det
        top = u * (d // b)
        options = []
        for m in (1, 2):
            for q in translations(config, m):
                z = tuple(d * a for a in q)
                options.append((m, z, tuple(-a for a in z), 30 * d - m * top))
        for y in survivors((0,) * 5, tuple(d * a for a in Q), options, 30 * d):
            g = gcd(d, top, *y)
            points.add((d // g, tuple(a // g for a in y) + (top // g,)))
    assert len(points) == (529 if b == 2 else 1)
    return sorted(points)


def tight_clauses(config, d, point):
    """Enumerate afresh, including every equality at the box boundary."""
    def visit(m, i, n):
        q = shift(config, n)
        z = tuple(m * x + d * a for x, a in zip(point[:5], q))
        if i >= 0:
            low = -((30 * d - z[i]) // (Q[i] * d))
            high = (30 * d + z[i]) // (Q[i] * d)
            for v in range(low, high + 1):
                yield from visit(m, i - 1, n[:i] + (v,) + n[i + 1:])
            return
        p, a = positive(z) + m * point[5], negative(z)
        if p > 30 * d or a > 30 * d:
            return
        clause = []
        for sign, value in ((1, p), (-1, a)):
            if value != 30 * d:
                continue
            choices = [(0, sign) if x == 0 else (sign,) if sign * x > 0 else (0,)
                       for x in z]
            for mask in product(*choices):
                row = mask + (int(sign == 1),)
                clause.append((row, m, n))
        assert clause
        yield clause

    for m in (1, 2):
        yield from visit(m, 4, (0,) * 5)


def ceil_div(a, b):
    assert b > 0
    return -((-a) // b)


def project(rows):
    """Eliminate first variable. Exact over reals when all RHS vanish.
    For integer inequalities this returns necessary conditions.
    """
    bounds = {}

    def keep(a, b):
        g = gcd(*a)
        if g == 0:
            assert b <= 0
            return
        row = tuple(x // g for x in a)
        rhs = ceil_div(b, g)
        if row not in bounds or rhs > bounds[row]:
            bounds[row] = rhs

    pos, neg = [], []
    for a, b in rows:
        if a[0] > 0:
            pos.append((a, b))
        elif a[0] < 0:
            neg.append((a, b))
        else:
            keep(a[1:], b)
    for a, b in pos:
        for c, e in neg:
            keep(tuple(a[0] * y - c[0] * x for x, y in zip(a[1:], c[1:])),
                 a[0] * e - c[0] * b)
    return tuple(bounds.items())


def last_bounds(rows, j, tail):
    part = tuple((a[:j + 1], b - dot(a[j + 1:], tail)) for a, b in rows)
    for _ in range(j):
        part = project(part)
    return part


def branches(config):
    """Discard each branch admitting a fixed decreasing integer shift."""
    result = []
    for d, point in grid_points(config):
        for branch in product(*tight_clauses(config, d, point)):
            rows = tuple((a, 0) for a, _, _ in branch)
            for j in range(5, -1, -1):
                bounds = last_bounds(rows, j, (0,) * (5 - j))
                if not any(a[0] > 0 for a, _ in bounds):
                    break
            else:
                result.append((d, point, branch))
    assert len(result) == (10 if WITNESSES[config][0] == 2 else 1)
    return result


def sixth_digits(h, table):
    t, r = divmod(h, 30)
    return tuple(a * t + b for a, b in table[r][::-1])


def constant(n, r, table):
    c = correction(n[:4], r)
    return tuple(a - n[4] * b for a, b in zip(c, sixth_digits(r, table))) + (n[4],)


def offsets(branch, r, table):
    rows = []
    for a, m, n in branch:
        rhs = r + 1 - (0 if a[5] else m) - dot(a, constant(n, r, table))
        rows.append((a, ceil_div(rhs, m)))
    tail = ()
    for j in range(5, -1, -1):
        bounds = last_bounds(rows, j, tail)
        x = max(ceil_div(b, a[0]) for a, b in bounds if a[0] > 0)
        tail = (x,) + tail
    # This attainment check makes the projected lower bounds sufficient.
    assert all(dot(a, tail) >= b for a, b in rows)
    return tail


def places(h, table):
    g = (1, h + 1, h*h + h + 1, h*h * ((h+3)//2) + (3*h+2)//2)
    g += (dot(fifth_digits(h), g),)
    return g + (dot(sixth_digits(h, table), g),)


def value_key(period, r, x, y, table):
    """Descending forward differences for the degree-at-most-six expression."""
    values = [dot(places(period * s + r, table), tuple(s*a+b for a, b in zip(x, y)))
              for s in range(1, 8)]
    differences = []
    while values:
        differences.append(values[0])
        values = [v - u for u, v in zip(values, values[1:])]
    return tuple(differences[::-1])


def constituents(table):
    result = {}
    for config, (b, y, u) in WITNESSES.items():
        systems = branches(config)
        size = lcm(*(d for d, _, _ in systems))
        assert size == (4 if b == 2 else 5)
        for r in range(30 * size):
            if configuration(r, table) != config:
                continue
            options = []
            for d, point, rows in systems:
                slopes = tuple(a * (size // d) for a in point)
                intercept = offsets(rows, r, table)
                key = value_key(30 * size, r, slopes, intercept, table)
                options.append((key, slopes, intercept))
            _, slopes, intercept = min(options)
            assert slopes == tuple(a * (size // b) for a in y + (u,))
            # Collapse the temporary modulus 120 to 60 on the special classes.
            carry, residue = divmod(r, 30 * b)
            base = tuple(a - carry * v for a, v in zip(intercept, y + (u,)))
            key = (30 * b, residue)
            if key in result:
                assert result[key] == (y + (u,), base)
            result[key] = y + (u,), base
    assert len(result) == 135
    return result


def row_at(h, result):
    period = 60 if h % 30 in SPECIAL else 150
    s, r = divmod(h, period)
    return period, s, r, result[period, r]


def consequences(result, table):
    quartic = [expand(r, table)[4] for r in range(30)]
    terms = []
    for h in range(300):
        period, _, r, (x, y) = row_at(h, result)
        a = Fraction(x[5], period)
        b = y[5] - a * r
        c = Fraction(8, 45) * a
        e = a * quartic[h % 30] + b * Fraction(8, 45) + Fraction(x[4], 3 * period)
        terms.append((c, e))
    assert [6750 * terms[i][1] for i in (0, 60, 100)] == [1867, 1387, 1411]
    assert [270 * terms[i][1] for i in (1, 151)] == [47, 71]
    gaps = []
    for r, (a, b) in enumerate(terms):
        c, e = terms[(r + 1) % 300]
        leading = c - a
        if not leading:
            leading = 6 * c + e - b
            gaps.append(leading)
        assert leading and (leading < 0) == (r % 30 in SPECIAL)
    assert len(gaps) == 200 and min(gaps) == Fraction(716, 3375)


def compare(path, result, table):
    """Optional comparison with the direct prefix, separate from the proof."""
    with open(path, encoding="utf-8") as source:
        pairs = [tuple(map(int, line.split())) for line in source]
    assert [h for h, _ in pairs] == list(range(2, 247))
    for h, value in pairs:
        if h < 91:
            continue
        _, s, _, (x, y) = row_at(h, result)
        test = dot(places(h, table), tuple(s*a+b for a, b in zip(x, y)))
        assert (test == value) == (h >= 92)
    print("Compared orders 91 to 246. The last difference here is at 91.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--table", action="store_true")
    parser.add_argument("--compare", metavar="DIRECT_OUTPUT")
    args = parser.parse_args()
    table = formula()
    result = constituents(table)
    consequences(result, table)
    print("135 affine rows, least period 300, all adjacent signs checked")
    if args.table:
        print("period residue   six slopes   six intercepts")
        for (p, r), (x, y) in sorted(result.items()):
            print(p, r, *x, *y)
    if args.compare:
        compare(args.compare, result, table)


if __name__ == "__main__":
    main()

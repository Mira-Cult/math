"""Check candidates and generate lower-bound cases for ALL_SEVENTH.md."""
import sys

from exact_seventh import configuration, constant, constituents, places, row_at, sixth_digits
from seventh import Q, SPECIAL, shift, translations
from sixth import dot, fifth_digits, formula, negative, positive


def digits(h, result):
    _, t, _, (x, y) = row_at(h, result)
    return tuple(a*t + b for a, b in zip(x, y))


def value(h, result, table):
    return dot(digits(h, result), places(h, table))


def signs(result, table):
    """Compare every order 92..275. From 276 use Newton differences."""
    def difference(h):
        return value(h + 1, result, table) - value(h, result, table)

    assert value(91, result, table) == 40367109492
    for h in range(92, 276):
        drop = h >= 245 and h % 30 in SPECIAL and h not in (255, 275)
        assert difference(h) * (-1 if drop else 1) > 0
    for h in range(276, 576):
        sign = -1 if h % 30 in SPECIAL else 1
        row = [sign * difference(h + 300*j) for j in range(7)]
        assert row[0] > 0
        while row:
            assert row[0] >= 0
            row = [b - a for a, b in zip(row, row[1:])]


def exclude(h, period, m, base, slope):
    """Rule out an affine collision vector for every integer step >= 0."""
    step = 0
    while True:
        order = h + period * step
        v = tuple(a + step*b for a, b in zip(base, slope))
        if positive(v) > order:
            gap = positive(v) - order
            change = sum(a for x, a in zip(v, slope) if x > 0) - period
        else:
            gap = negative(v) - (order - m)
            assert gap > 0, (h, step, m, v)
            change = -sum(a for x, a in zip(v, slope) if x < 0) - period
        if change >= 0:
            return
        step += (gap - 1) // (-change) + 1


def admissible(h, period, initial, slope, columns):
    bounds = (48, 24, 12, 6, 3)

    def visit(m, i, a, b):
        if i < 0:
            exclude(h, period, m, a, b)
            return
        x, y = columns[i]
        remaining = bounds[i - 1] if i else 0
        for k in range(-bounds[i], bounds[i] + 1):
            base = a[i] + k*x[i]
            change = b[i] + k*y[i]
            if base > h + remaining and change >= period:
                continue
            if -base > h + remaining and -change >= period:
                continue
            visit(m, i - 1, tuple(v + k*w for v, w in zip(a, x)),
                  tuple(v + k*w for v, w in zip(b, y)))

    for m in (1, 2):
        visit(m, 4, tuple(m*a for a in initial), tuple(m*a for a in slope))


def inverse(config, q):
    n = [0] * 5
    for i in reversed(range(5)):
        n[i] = (shift(config, n)[i] - q[i]) // Q[i]
    assert shift(config, n) == q
    return tuple(n)


def case(h, result, table):
    period, _, _, (slope, _) = row_at(h, result)
    scale = period // 30
    config = configuration(h, table)
    initial = digits(h, result)
    cap = (h, h, (h + 1) // 2, fifth_digits(h)[3], sixth_digits(h, table)[4])
    limits = tuple(scale*a for a in Q)
    for i in range(5):
        assert 0 <= initial[i] <= cap[i] - int(i > 0)
        assert 0 <= slope[i] <= limits[i]
        if initial[i] == 0:
            assert slope[i] == 0
    assert 3 * initial[5] > h and 3 * slope[5] > period
    assert digits(h + period, result) == tuple(a + b for a, b in zip(initial, slope))

    def relation(n):
        return (constant(n, h, table),
                tuple(scale*a for a in shift(config, n)) + (0,))

    columns = []
    for j in range(5):
        n = tuple(int(i == j) for i in range(5))
        x, y = relation(n)
        assert constant(n, h + period, table) == tuple(a + b for a, b in zip(x, y))
        assert dot(x, places(h, table)) == 0
        columns.append((x, y))
    admissible(h, period, initial, slope, columns)

    # A sufficient list for earlier trials, all with nonnegative top correction.
    shifts = []
    for m in (1, 2):
        for q in translations(config, m):
            if scale * positive(q) >= period - m * slope[5]:
                continue
            n = inverse(config, q)
            if n[4] < 0:
                continue
            x, y = relation(n)
            assert x[5] == n[4] and y[5] == 0
            shifts.append((m, x[5], *x[:5], *y[:5]))
    print(h, period, len(shifts))
    print(*initial, *slope, *cap, *limits)
    for row in shifts:
        print(*row)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    table = formula()
    result = constituents(table)
    signs(result, table)
    starts = [h for h in range(92, 242) if h < 152 or h % 30 not in SPECIAL]
    assert len(starts) == 135
    for h in starts:
        case(h, result, table)
    print(-1)
    print("135 candidate progressions and all difference signs checked", file=sys.stderr)


if __name__ == "__main__":
    main()

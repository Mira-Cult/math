"""Exact, solver-free finite steps from SIXTH.md. Python 3.11+."""
from fractions import Fraction
from functools import cache
from itertools import product


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def positive(x):
    return sum(max(0, a) for a in x)


def negative(x):
    return sum(max(0, -a) for a in x)


# Coordinates in this part are sixfold, so the 1/6 grid is integral.
LOW = (0, 0, 0, 0)
HIGH = (180, 180, 90, 120)


def shifts(odd):
    """A finite subset of the limit lattice suffices here."""
    for j, k in product(range(-2, 1), (0, 15)):
        v = ((-5 if odd else 5) * j, 5 * j, 5 * j)
        for n in product(range(-3, 3), repeat=3):
            q = tuple(30 * a + k + b for a, b in zip(n, v)) + (20 * j,)
            q = tuple(6 * x for x in q)
            if positive(q) < 84 and negative(add(HIGH, q)) < 180:
                yield q


def uncovered(low, high, candidates):
    """Partition the closed integer box by a longest side."""
    active = []
    for q in candidates:
        pmin = positive(add(low, q))
        nmin = negative(add(high, q))
        if pmin >= 84 or nmin >= 180:
            continue
        if positive(add(high, q)) < 84 and negative(add(low, q)) < 180:
            return
        active.append(q)
    if low == high:
        yield low
        return
    i = max(range(4), key=lambda a: high[a] - low[a])
    mid = (low[i] + high[i]) // 2
    yield from uncovered(low, high[:i] + (mid,) + high[i + 1:], active)
    yield from uncovered(low[:i] + (mid + 1,) + low[i + 1:], high, active)


@cache
def centers(odd):
    candidates = list(shifts(odd))
    assert len(candidates) == (34 if odd else 32)
    points = []
    for x in uncovered(LOW, HIGH, candidates):
        assert all(a % 6 == 0 for a in x)
        assert all(0 < a < b for a, b in zip(x, HIGH))
        points.append(tuple(a // 6 for a in x))
    assert len(set(points)) == len(points) == 12
    return tuple(sorted(points))


# Coordinates are now unscaled. The order is h = 30t + r.
def fifth_digits(h):
    """Use the eventual positional formula of EXACT_ANALYTIC_TAIL.md."""
    t, r = divmod(h, 6)
    return (
        (t + 1, t, t, 4 * t),
        (5 * t + 2, t, t + 1, 4 * t),
        (t + 1, t, t + 1, 4 * t + 1),
        (5 * t + 3, t + 1, t, 4 * t + 2),
        (t + 2, t + 1, t, 4 * t + 3),
        (5 * t + 5, t + 1, t + 1, 4 * t + 3),
    )[r]


def carry_range(b, a):
    """All n with -30 <= b - a*n <= 14 for positive a."""
    return range((b - 14 + a - 1) // a, (b + 30) // a + 1)


def carries(c, odd):
    x, y, z, w = c
    alpha = 25 if odd else 5
    for v in carry_range(w, 20):
        for l in carry_range(z - 5 * v, 15):
            for k in carry_range(y + 15 * l - 5 * v, 30):
                for j in carry_range(x - 15 * l - alpha * v, 30):
                    a = (x - 30 * j - 15 * l - alpha * v,
                         y - 30 * k + 15 * l - 5 * v,
                         z - 15 * l - 5 * v,
                         w - 20 * v)
                    p, n = positive(a), negative(a)
                    if p > 14 or n > 30:
                        continue
                    assert all(a) and ((p == 14) != (n == 30))
                    if p == 14:
                        row = tuple(int(b > 0) for b in a) + (1,)
                    else:
                        row = tuple(-int(b < 0) for b in a) + (0,)
                    yield (j, k, l, v), row


def correction(carry, r):
    j, k, l, v = carry
    a = (-(r + 1) * j - k - (r // 2) * l,
         j - r * k + ((r + 1) // 2) * l,
         k - ((r + 3) // 2) * l, l, v)
    return add(a, tuple(-v * x for x in fifth_digits(r)) + (0,))


def inequalities(c, r):
    rows, rhs = [], []
    for carry, row in carries(c, r % 2):
        rows.append(row)
        rhs.append(r + row[4] - dot(row, correction(carry, r)))
    assert len(rows) == 5 and any(row[4] for row in rows)
    return tuple(rows), tuple(rhs)


def minor(m, i, j):
    return tuple(row[:j] + row[j + 1:] for row in m[:i] + m[i + 1:])


def det(m):
    if not m:
        return 1
    return sum((-1)**j * x * det(minor(m, 0, j))
               for j, x in enumerate(m[0]) if x)


@cache
def scaled_inverse(m):
    """Five times the inverse. Check the product explicitly."""
    d = det(m)
    assert abs(d) == 5
    result = tuple(tuple((d // 5) * (-1)**(i + j) * det(minor(m, i, j))
                         for i in range(5)) for j in range(5))
    for i, row in enumerate(result):
        for j, col in enumerate(zip(*m)):
            assert dot(row, col) == 5 * int(i == j)
    assert min(result[4]) == 1
    return result


def slacks(weights, target):
    if not weights:
        if target == 0:
            yield ()
        return
    for i in range(target // weights[0] + 1):
        for tail in slacks(weights[1:], target - i * weights[0]):
            yield (i,) + tail


def best_at(c, r):
    """Return (slope, intercept) pairs from highest place to lowest."""
    m, b = inequalities(c, r)
    inverse = scaled_inverse(m)
    weights = inverse[4]
    best = []
    for slack in slacks(weights, (-dot(weights, b)) % 5):
        v = add(b, slack)
        u = tuple(dot(row, v) for row in inverse)
        assert all(a % 5 == 0 for a in u)
        u = tuple(a // 5 for a in u)
        assert tuple(dot(row, u) for row in m) == v
        best.append(tuple(zip(c + (16,), u))[::-1])
    assert best
    return min(best)


def formula():
    return tuple(min(best_at(c, r) for c in centers(r % 2)) for r in range(30))


def evaluate(h, table):
    """Evaluate the eventual expression even when h is below its range."""
    t, r = divmod(h, 30)
    old = (1, h + 1, h * h + h + 1, h * h * ((h + 3) // 2) + (3 * h + 2) // 2)
    places = old + (dot(old, fifth_digits(h)),)
    return dot(places, tuple(a * t + b for a, b in table[r][::-1]))


def expand(r, table):
    """Exact Lagrange interpolation of a known degree-at-most-five expression."""
    nodes = [r + 30 * i for i in range(1, 7)]
    polynomial = (0,) * 6
    for x in nodes:
        p = (Fraction(evaluate(x, table)),)
        for y in nodes:
            if x != y:
                p = tuple((b - y * a) / (x - y)
                          for a, b in zip(p + (0,), (0,) + p))
        polynomial = add(polynomial, p)
    return polynomial


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for odd in (0, 1):
        print("odd" if odd else "even", *centers(odd))
    table = formula()
    for r, pairs in enumerate(table):
        print(f"{r:2}", *(f"{a}t{b:+}" for a, b in pairs[::-1]))
    polys = [expand(r, table) for r in range(30)]
    assert all(p[5] == Fraction(8, 45) for p in polys)
    quartics = [p[4] for p in polys]
    assert min(quartics) == Fraction(3, 10)
    assert max(quartics) == Fraction(59, 90)
    assert [90 * quartics[r] for r in (0, 6, 10, 15)] == [49, 43, 47, 38]
    assert [90 * a for a in polys[3]] == [-27, -18, 0, -2, 47, 16]
    print("360 center minima, 30 constituents, all checks passed")


if __name__ == "__main__":
    main()

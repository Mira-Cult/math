"""Solver-free verification for every h >= 30. See ALL_ORDERS.md."""
from itertools import product
from math import comb, gcd

from sixth import add, correction, dot, expand, fifth_digits, formula, negative, positive


def kernel(n, r):
    """Return the coefficient of t and constant term in K(30t+r)n."""
    if len(n) == 3:
        n += (0,)
        size = 4
    else:
        size = 5
    a = correction(n, r)[:size]
    b = correction(n, r + 30)[:size]
    return tuple(y - x for x, y in zip(a, b)), a


def candidate(d, r, table):
    """d lower places, followed by the most significant digit."""
    if d == 3:
        return (25 if r % 2 else 5, 5, 5, 20), fifth_digits(r)
    slopes, constants = zip(*table[r][::-1])
    return slopes, constants


def verify_canonical(d, r, x, y):
    """All inequalities are affine, so check slopes and values at t=1."""
    cap = (30, 30, 15, 20)[:d]
    bounds = (r + 1, r, (r + 1) // 2, fifth_digits(r)[3])[:d]
    for a, b, m, c in zip(x[:d], y[:d], cap, bounds):
        assert 0 <= a <= m and 0 < a + b < m + c
    assert x[d] > 15 and 2 * (x[d] + y[d]) >= 30 + r
    # Relax the lower remainder bounds for earlier trials. The units
    # digit remains at most h. Other upper endpoints may be included.
    return tuple(zip(cap, (r,) + bounds[1:], strict=True))


def block_collision(x, y, r):
    """Reject this affine representation at every integer t >= 1."""
    t = 1
    while True:
        h = 30 * t + r
        v = tuple(a * t + b for a, b in zip(x, y))
        if positive(v) > h:
            gap = positive(v) - h
            slope = sum(a for a, b in zip(x, v) if b > 0) - 30
        else:
            gap = negative(v) - (h - 1)
            assert gap > 0, (r, t, v)
            slope = -sum(a for a, b in zip(x, v) if b < 0) - 30
        if slope >= 0:
            return
        t += (gap - 1) // (-slope) + 1


def admissible(d, r, x, y):
    ranges = [range(-b, b + 1) for b in (8, 7, 4, 2)[:d]]
    for n in product(*ranges):
        a, b = kernel(n, r)
        block_collision(add(x, a), add(y, b), r)


# Rational vertices are homogeneous tuples (digit numerators, s numerator,
# positive common denominator), s = 1/t. Each value in the vertex dictionary
# records active inequalities as a bit set.
def initial_box(low, high):
    vertices = {}
    for bits in product(range(2), repeat=len(low) + 1):
        s = bits[-1]
        bounds = [(low, high)[b][i] for i, b in enumerate(bits[:-1])]
        v = tuple(a + b * s for a, b in bounds) + (s, 1)
        active = sum(1 << (2 * i + b) for i, b in enumerate(bits))
        vertices[v] = vertices.get(v, 0) | active
    return vertices


def value(v, a):
    # Unroll the frequent homogeneous dot products.
    return (v[0] * a[0] + v[1] * a[1] + v[2] * a[2] + v[3] * a[3]
            + v[4] * a[4] + (v[5] * a[5] if len(v) == 6 else 0))


def clip(vertices, row, flag):
    """Intersect the polytope with row >= 0."""
    pos, neg, kept = [], [], {}
    for u, active in vertices.items():
        f = value(u, row)
        if f > 0:
            pos.append((u, active, f))
            kept[u] = active
        elif f < 0:
            neg.append((u, active, f))
        else:
            kept[u] = active | flag
    for u, a, f in pos:
        for v, b, g in neg:
            shared = a & b
            if shared.bit_count() < len(u) - 2:
                continue
            if any((incidence & shared) == shared
                   for w, incidence in vertices.items() if w != u and w != v):
                continue
            x = tuple(f * j - g * i for i, j in zip(u, v))
            divisor = gcd(*x)
            z = tuple(i // divisor for i in x)
            assert z[-1] > 0 and value(z, row) == 0
            assert z not in kept
            kept[z] = shared | flag
    return kept


def exclude(vertices, clauses, flag):
    """Exclude all positive-s integer-scaled solutions. Return tree size."""
    if not any(v[-2] > 0 for v in vertices):
        return 1
    pending = []
    for clause in clauses:
        options = []
        score = 0
        for row in clause:
            pos = neg = zero = 0
            for v in vertices:
                f = value(v, row)
                if f > 0:
                    pos += 1
                elif f < 0:
                    neg += 1
                elif v[-2] > 0:
                    zero += 1
            if not neg:
                break  # One option holds throughout.
            if pos or zero:
                options.append(row)
                score += 2 * pos + zero
        else:
            if not options:
                return 1  # This clause cannot hold at positive s.
            pending.append((len(options), score, options))
    assert pending, "Failed to exclude earlier trial"
    pending.sort()
    options = pending[0][2]
    rest = [rows for _, _, rows in pending[1:]]
    row = max(options, key=lambda a: sum(value(v, a) >= 0 for v in vertices))
    nodes = 1 + exclude(clip(vertices, row, flag), rest, flag << 1)
    if len(options) > 1:
        # The failed test is row <= -s at an integer trial.
        opposite = tuple(-a - int(i == len(row) - 2) for i, a in enumerate(row))
        others = [[a for a in options if a != row]] + rest
        nodes += exclude(clip(vertices, opposite, flag), others, flag << 1)
    return nodes


def failures(d, r, top):
    """One clause per carry. Each row tests a subset-budget violation."""
    clauses = []
    cap = (30, 30, 15, 20)[:d]
    for n in product(*([range(-2, 3)] * (d - 1) + [range(3)])):
        a, b = kernel(n, r)
        assert a[d] == 0 and b[d] == n[-1]
        if positive(a[:d]) >= 30 - top[0] or negative(add(cap, a[:d])) >= 30:
            continue
        clause = []
        for m in product(range(2), repeat=d):
            u, v = dot(m, a[:d]), dot(m, b[:d])
            clause.append(m + (v + top[1] + b[d] - r - 1, u + top[0] - 30))
            clause.append(tuple(-i for i in m) + (-v - r, -u - 30))
        clauses.append(clause)
    assert len(clauses) == (11 if d == 3 else 32 + 2 * (r % 2))
    return clauses


def minimal(d, r, x, y, cap):
    target = list(zip(x, y))
    nodes = 0
    for i in range(d + 1):
        low, high = [(0, 0)] * d, list(cap)
        top = target[d]
        if i == d:
            top = (x[d], y[d] - 1)
        else:
            for j in range(i + 1, d):
                low[j] = high[j] = target[j]
            high[i] = (x[i], y[i] - 1)
        vertices = initial_box(low, high)
        nodes += exclude(vertices, failures(d, r, top), 1 << (2 * (d + 1)))
    return nodes


def increasing(table):
    """Expand F_{r+1}(31+z) - F_r(30+z) in nonnegative z."""
    def shift(p, c):
        return [sum(comb(i, j) * a * c**(i - j)
                    for i, a in enumerate(p) if i >= j) for j in range(6)]

    f = [expand(r, table) for r in range(30)]
    for r in range(30):
        p = shift(f[(r + 1) % 30], 31)
        q = shift(f[r], 30)
        assert p[5] == q[5] and all(a > b for a, b in zip(p[:5], q[:5]))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    table = formula()
    for d in (3, 4):
        nodes = 0
        for r in range(30):
            x, y = candidate(d, r, table)
            cap = verify_canonical(d, r, x, y)
            admissible(d, r, x, y)
            nodes += minimal(d, r, x, y, cap)
        print(f"gamma_{d + 2}  {30 * (d + 1)} windows  {nodes} nodes", flush=True)
    increasing(table)
    print("All orders h >= 30 checked, including strict increase of gamma_6")


if __name__ == "__main__":
    main()
